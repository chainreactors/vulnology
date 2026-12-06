import Vulnology.Theories.Material
import Vulnology.CWE.PlatformApiAvailability
import Vulnology.CWE.JavaCallSites
import Vulnology.Theories.SourceInspectionRule

namespace CWE.APIAvailability.Java

open JavaObjectMethod

structure Surface where
  release : Nat
  entry : String
  signatureRevision : String
  members : List String
  deriving DecidableEq, Lean.FromJson

structure Toolchain where
  launcher : String
  runtimeModules : String
  signatureArchive : String
  symbolReader : String
  deriving DecidableEq, Lean.FromJson

structure Report extends Toolchain where
  format : String
  source_sha256 : String
  compileRelease : Nat
  runtime : Nat
  input : String
  outputs : List String
  calls : List Calls.Report
  surfaces : List Surface
  deriving Lean.FromJson

structure Review extends Toolchain where
  sourceRevision : String
  reportRevision : String
  compiler : Compiler
  runtime : Nat
  surfaces : Option (List Surface)
  family : String
  targets : Option (List Nat)
  entry : String
  deriving Lean.FromJson

inductive Error where
  | header (reason : JavaObjectMethod.Error)
  | differentSource | differentToolchain | differentPlatform | unknownVersions | differentVersions
  | unknownInventory | differentInventory | unsupportedMember | differentInvocation | unknownEntry
  | differentTarget | inconsistentCurrent
  deriving DecidableEq

private def member (name : String) := "java.lang.String#" ++ name ++ "()Ljava/lang/String;"

private def validateSurfaces (r : Report) (a : Review) : Except Error Unit := do
  let approved ← CheckedInput.require .unknownInventory a.surfaces
  if r.toToolchain != a.toToolchain ||
      ![r.launcher,r.runtimeModules,r.signatureArchive,r.symbolReader].all SourceDigest.isSha256 ||
      a.compiler.launcher != r.launcher then throw .differentToolchain
  if r.runtime != a.runtime || r.runtime ≤ 11 || r.compileRelease != 11 || a.family != "Java SE" then
    throw .differentPlatform
  if r.surfaces != approved || r.surfaces.map (·.release) != [8,11,r.runtime] then throw .differentInventory
  let [old,next,current] := r.surfaces | throw .differentInventory
  if old.entry != "8/java.base/java/lang/String.sig" || next.entry != "B/java.base/java/lang/String.sig" ||
      current.entry != "lib/modules" || current.signatureRevision != r.runtimeModules then throw .differentInventory
  for s in r.surfaces do
    if !SourceDigest.isSha256 s.signatureRevision || !s.members.Nodup ||
        !s.members.all ([member "strip",member "trim"].contains ·) then throw .unsupportedMember

private def call (r : Calls.Report) (entry name src sr rr : String) (a : Review) : Except Error Unit := do
  let accepted : JavaObjectMethod.Approval := ⟨a.sourceRevision,a.reportRevision,⟨"EditionTitle",entry,1⟩,a.compiler⟩
  let sites ← (r.checked "witness-java-platform-call/1" src sr rr (some accepted)).mapError Error.header
  let [site] := sites | throw .differentTarget
  let signature ← site.exactTarget.mapError Error.header
  if signature != ⟨⟨"java.lang.String",name,0⟩,[]⟩ || site.target.role != .ordinary then throw .differentTarget

def usage : SourceInspection.Rule Report Review Error Assessment where
  inspect r src sr rr a := do
    if r.format != "witness-java-platform-methods/1" ||
        sr != "0096a1a838bdac93df54b0fc2f84efd3c07fd95f9f8b8bc6d36d916fcd9da8b4" ||
        sr != r.source_sha256 then throw .differentSource
    validateSurfaces r a
    let [title,caption] := r.calls | throw .differentInvocation
    call title "title" "strip" src sr rr a
    call caption "caption" "trim" src sr rr a
    if r.input != "  Blue  " || r.outputs != ["Blue"," Blue "] then throw .differentInvocation
    let name ← match a.entry with
      | "title" => pure "strip"
      | "caption" => pure "trim"
      | _ => throw .unknownEntry
    let targets ← CheckedInput.require .unknownVersions a.targets
    if !targets.Nodup || !targets.contains r.runtime || !targets.all ((r.surfaces.map (·.release)).contains ·) then
      throw .differentVersions
    let symbols := r.surfaces.map fun s => (s.release,s.members.contains (member name))
    if !(symbols.contains (r.runtime,true) && symbols.contains (r.compileRelease,true)) then throw .inconsistentCurrent
    return ⟨true,r.runtime,targets,symbols⟩
  meaning e := CallToNonUbiquitousAPI e.evolution standardAPI ()
  decideMeaning _ := inferInstance

end CWE.APIAvailability.Java
