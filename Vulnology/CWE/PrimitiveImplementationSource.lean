import Vulnology.Theories.Material
import Vulnology.CWE.PrimitiveImplementation
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PrimitiveImplementation.Source

open PythonSource.FunctionReceipt

structure Sites where
  guard : Nat
  call : Nat
  skip : Nat
  deriving Lean.FromJson

structure Receipt extends Header where
  provider : String
  entrypoint : String
  image : String
  algorithm : String
  sites : Sites
  selected : Bool
  trace : List Nat
  inputHex : String
  outputHex : Option String
  deriving Lean.FromJson

structure Build where
  runtime : String
  interpreter : String
  provider : String
  entrypoint : String
  image : String
  deriving Lean.FromJson, DecidableEq, BEq

structure Standard where
  name : String
  edition : String
  deriving Lean.FromJson, DecidableEq, BEq

structure Assessment where
  reference : String
  standard : Standard
  algorithm : String
  build : Build
  nonstandard : Option Bool
  unproven : Option Bool
  noncompliant : Option Bool
  permittedBuilds : Option (List Build)
  deriving Lean.FromJson

structure Review extends Approval where
  callSite : Nat
  cryptographicNeed : Option Bool
  applicable : Option Standard
  assessment : Assessment
  deriving Lean.FromJson

inductive Error where
  | header (error : PythonSource.FunctionReceipt.Error) | unknownAlgorithm | invalidSource
  | unknownProvider | unknownNeed | unknownStandard | differentStandard | wrongCall | differentBuild
  | invalidReview | openAssessment | differentExecution
  deriving DecidableEq

private def vector : String → Option String
  | "blake2s" => some "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"
  | "blake2b" => some ("ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d" ++
      "17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")
  | _ => none

private def Build.valid (b : Build) : Bool :=
  ![b.runtime, b.provider, b.entrypoint].any (fun s => s.toList.all Char.isWhitespace) &&
    SourceDigest.isSha256 b.interpreter && SourceDigest.isSha256 b.image

private def Receipt.checkCall (r : Receipt) (source : String) : Except Error Build := do
  let digest ← CheckedInput.require .unknownAlgorithm (vector r.algorithm)
  let [data, lib, gate] := r.parameters | throw .invalidSource
  let head := "def " ++ r.entry ++ "(" ++ data ++ ", " ++ lib ++ ", " ++ gate ++ "):\n    "
  let branch := "if " ++ gate ++ ":\n        "
  let call := "return " ++ lib ++ "." ++ r.algorithm ++ "(" ++ data ++ ").hexdigest()\n    "
  if source != head ++ branch ++ call ++ "return None\n" || r.sites.guard != head.utf8ByteSize ||
      r.sites.call != (head ++ branch).utf8ByteSize || r.sites.skip != (head ++ branch ++ call).utf8ByteSize
      then throw .invalidSource
  let b : Build := ⟨r.python, r.python_sha256, r.provider, r.entrypoint, r.image⟩
  if !b.valid || b.provider != "_blake2" || b.entrypoint != r.algorithm then throw .unknownProvider
  if r.inputHex != "616263" || r.trace != [r.sites.guard, if r.selected then r.sites.call else r.sites.skip] ||
      r.outputHex != (if r.selected then some digest else none) then throw .differentExecution
  return b

private def Assessment.concerns (a : Assessment) : Except Error (List ImplementationConcern) := do
  if a.reference.toList.all Char.isWhitespace then throw .invalidReview
  if let some roster := a.permittedBuilds then
    if !roster.Nodup || !roster.all Build.valid then throw .invalidReview
  let disallowed := a.permittedBuilds.map (fun roster => !roster.contains a.build)
  let decisions : List (ImplementationConcern × Option Bool) :=
    [(.nonstandard, a.nonstandard), (.unproven, a.unproven), (.disallowed, disallowed), (.noncompliant, a.noncompliant)]
  let adverse := decisions.filterMap (fun (kind, decision) => if decision == some true then some kind else none)
  if adverse.isEmpty && decisions.any (fun (_, d) => d.isNone) then throw .openAssessment
  return adverse

structure Evidence where
  use : Use Unit String Build Standard
  findings : List (Finding Unit String Build Standard)

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r source sr rr a := do
    (r.toHeader.check "witness-python-primitive-implementation/1" source sr rr a.toApproval).mapError Error.header
    let observed ← r.checkCall source
    if r.sites.call != a.callSite then throw .wrongCall
    let needed ← CheckedInput.require .unknownNeed a.cryptographicNeed
    let standard ← CheckedInput.require .unknownStandard a.applicable
    if standard.name.toList.all Char.isWhitespace || standard.edition.toList.all Char.isWhitespace then throw .unknownStandard
    let review := a.assessment
    if standard != review.standard then throw .differentStandard
    if r.algorithm != review.algorithm || observed != review.build then throw .differentBuild
    let reasons ← review.concerns
    let actual : PrimitiveImplementation Unit String Build := ⟨(), r.algorithm, observed⟩
    return ⟨⟨if needed then some () else none, if r.selected then some actual else none, [standard]⟩,
      reasons.map (fun k => ⟨⟨(), review.algorithm, review.build⟩, review.standard, k⟩)⟩
  meaning e := UseOfCryptographicPrimitiveWithRiskyImplementation e.use e.findings
  decideMeaning _ := inferInstance

end CWE.PrimitiveImplementation.Source
