import Vulnology.Theories.Material
import Vulnology.CWE.AndroidComponents
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

/-! The supported source fragment has explicit exported flags, a single local
signature permission, and a fixed target SDK. The report is generated after
aapt2 links and reads back the binary manifest. -/
namespace CWE.Android.Manifest
open CWE.Android

structure Entry where
  kind : Kind
  name : String
  exported : Bool
  permission : Option String
  authority : Option String
  actions : List String
  deriving Lean.FromJson

structure Declaration where
  package : String
  minSdk : Nat
  targetSdk : Nat
  signaturePermission : String
  components : List Entry
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  aaptRevision : String
  frameworkRevision : String
  apkRevision : String
  binaryXmlRevision : String
  declaration : Declaration
  deriving Lean.FromJson

private def attr (name value : String) := " android:" ++ name ++ "=\"" ++ value ++ "\""
private def tag : Kind → String
  | .activity => "activity" | .service => "service" | .receiver => "receiver" | .provider => "provider"

def Entry.render (e : Entry) : String :=
  let t := tag e.kind
  let head := "    <" ++ t ++ attr "name" e.name ++ e.authority.elim "" (attr "authorities") ++
    attr "exported" (toString e.exported) ++ e.permission.elim "" (attr "permission") ++
    (if e.kind == .provider then attr "grantUriPermissions" "false" else "")
  if e.actions.isEmpty then head ++ "/>\n"
  else head ++ ">\n" ++ String.join (e.actions.map (fun a =>
    "      <intent-filter><action" ++ attr "name" a ++ "/></intent-filter>\n")) ++ "    </" ++ t ++ ">\n"

def Declaration.render (d : Declaration) : String :=
  "<manifest xmlns:android=\"http://schemas.android.com/apk/res/android\" package=\"" ++ d.package ++ "\">\n" ++
  "  <uses-sdk" ++ attr "minSdkVersion" (toString d.minSdk) ++ attr "targetSdkVersion" (toString d.targetSdk) ++ "/>\n" ++
  "  <permission" ++ attr "name" d.signaturePermission ++ attr "protectionLevel" "signature" ++ "/>\n" ++
  "  <application>\n" ++ String.join (d.components.map Entry.render) ++ "  </application>\n</manifest>\n"

structure Toolchain where
  sourceRevision : String
  reportRevision : String
  aaptRevision : String
  frameworkRevision : String
  apkRevision : String
  binaryXmlRevision : String
  deriving Lean.FromJson

inductive ManifestError where
  | differentSource | differentReport | differentCompiler | differentFramework | differentBinary
  | unsupportedManifest | differentDeclaration | missingComponent | ambiguousComponent
  deriving DecidableEq, Repr

def selectComponent (r : Report) (source sr rr : String) (tools : Toolchain) (name : String) :
    Except ManifestError Entry := do
  if !SourceDigest.isSha256 sr || tools.sourceRevision != sr || r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || tools.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.aaptRevision || r.aaptRevision != tools.aaptRevision then throw .differentCompiler
  if !SourceDigest.isSha256 r.frameworkRevision || r.frameworkRevision != tools.frameworkRevision then throw .differentFramework
  if !SourceDigest.isSha256 r.apkRevision || r.apkRevision != tools.apkRevision then throw .differentBinary
  if !SourceDigest.isSha256 r.binaryXmlRevision || r.binaryXmlRevision != tools.binaryXmlRevision then throw .differentBinary
  let d := r.declaration
  if r.format != "witness-android-manifest/1" || d.minSdk != 33 || d.targetSdk != 35 || source.utf8ByteSize > 32768 then
    throw .unsupportedManifest
  if d.render != source then throw .differentDeclaration
  CheckedInput.lookupUnique .missingComponent .ambiguousComponent name (d.components.map fun c => (c.name,c))

structure Authority where
  caller : String
  component : String
  operation : Operation
  allowed : Bool
  deriving Lean.FromJson

structure Subject where
  caller : String
  separateUid : Bool
  permission : Option String
  granted : Option Bool
  deriving Lean.FromJson

structure Review extends Toolchain where
  scope : String
  component : String
  operation : Operation
  caller : String
  subject : Option Subject
  authority : Option Authority
  deriving Lean.FromJson

inductive Error where
  | manifest (reason : ManifestError)
  | runtimeUnobserved | unsupportedOperation | unknownSubject | unknownAuthority
  | differentSubject | differentAuthority | differentPermission | unknownGrant | unsupportedUid
  deriving DecidableEq, Repr

/-- For the reviewed ordinary, separate-UID caller, a private declaration
denies this manifest route. An exported declaration with a permission consumes
an independent grant decision for that exact caller and permission. -/
def exported : SourceInspection.Rule Report Review Error (Admission String String) where
  inspect r source sr rr review := do
    let c ← (selectComponent r source sr rr review.toToolchain review.component).mapError .manifest
    if review.scope != "manifest" then throw .runtimeUnobserved
    if !c.kind.supports review.operation then throw .unsupportedOperation
    let subject ← CheckedInput.require .unknownSubject review.subject
    if subject.caller != review.caller || review.caller.isEmpty then throw .differentSubject
    if !subject.separateUid || review.caller == r.declaration.package then throw .unsupportedUid
    let policy ← CheckedInput.require .unknownAuthority review.authority
    if policy.caller != review.caller || policy.component != c.name || policy.operation != review.operation then
      throw .differentAuthority
    let granted ← if !c.exported then pure false else
      match c.permission with
      | none => pure true
      | some permission => do
        if permission != r.declaration.signaturePermission || subject.permission != some permission then throw .differentPermission
        CheckedInput.require .unknownGrant subject.granted
    return ⟨⟨c.name,r.declaration.package,c.kind⟩,review.caller,review.operation,c.exported,granted,policy.allowed⟩
  meaning := ImproperExportOfAndroidComponents
  decideMeaning _ := inferInstance

end CWE.Android.Manifest
