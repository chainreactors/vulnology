import Vulnology.Theories.Material
import Vulnology.CWE.AspnetDebugBinary
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.BulletinBuild

structure Member where
  name : String
  sha256 : String
  deriving Lean.FromJson

structure Metadata where
  assembly : String
  debugModes : List Nat
  httpContext : Bool
  deriving Lean.FromJson

structure Edition where
  configuration : String
  members : List Member
  dllRevision : String
  metadata : Metadata
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  projectRevision : String
  sdk : String
  dotnet_sha256 : String
  editions : List Edition
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  projectRevision : String
  reportRevision : String
  sdk : String
  dotnet_sha256 : String
  product : String
  included : Option Bool
  configuration : String
  selectedDll : Option String
  deriving Lean.FromJson

structure Input where
  report : Report
  project : String
  projectRevision : String

inductive Error where
  | wrongFormat | differentSource | differentProject | differentReport | differentTool
  | invalidEditions | invalidInventory | differentAssembly | invalidMode | unknownProduct
  | unknownMembership | unknownEdition | unknownBinary | differentBinary
  deriving DecidableEq

/-- The singleton component and DLL describe only the reviewed product slice. -/
structure Component where
  included : Bool
  debug : Bool

def Component.inventory (e : Component) : ProductBinaries Unit Unit :=
  ⟨fun _ => e.included = true, fun _ => True, fun _ _ => True, fun _ => e.debug = true⟩

theorem Component.contains_iff (e : Component) :
    AspNetComponentContainsDebugBinary e.inventory ↔ e.included = true ∧ e.debug = true := by
  simp [AspNetComponentContainsDebugBinary, Component.inventory]

/-- These two metadata patterns are calibrated for this project and SDK. -/
private def inspectEdition (e : Edition) (configuration : String) (flags : Nat) : Except Error String := do
  if e.configuration != configuration then throw .invalidEditions
  if e.members.map Member.name != ["Bulletin.deps.json", "Bulletin.dll", "Bulletin.pdb", "web.config"] ||
      !(e.members.all fun m => SourceDigest.isSha256 m.sha256) then throw .invalidInventory
  let dll ← CheckedInput.lookupUnique .invalidInventory .invalidInventory "Bulletin.dll"
    (e.members.map fun m => (m.name, m.sha256))
  if e.dllRevision != dll then throw .differentBinary
  if e.metadata.assembly != "Bulletin" || !e.metadata.httpContext then throw .differentAssembly
  if e.metadata.debugModes != [flags] then throw .invalidMode
  return dll

def rule : SourceInspection.Rule Input Review Error Component where
  inspect input source sr rr review := do
    let r := input.report
    if r.format != "witness-dotnet-bulletin-build/1" then throw .wrongFormat
    if source.isEmpty || !SourceDigest.isSha256 sr || sr != review.sourceRevision || sr != r.sourceRevision then
      throw .differentSource
    let pr := input.projectRevision
    if input.project.isEmpty || !SourceDigest.isSha256 pr || pr != review.projectRevision || pr != r.projectRevision then
      throw .differentProject
    if !SourceDigest.isSha256 rr || rr != review.reportRevision then throw .differentReport
    if r.sdk != "8.0.428" || review.sdk != r.sdk || !SourceDigest.isSha256 r.dotnet_sha256 ||
        review.dotnet_sha256 != r.dotnet_sha256 then throw .differentTool
    let [debug, release] := r.editions | throw .invalidEditions
    let d ← inspectEdition debug "Debug" 263
    let p ← inspectEdition release "Release" 2
    if d == p then throw .invalidEditions
    if review.product.toList.all Char.isWhitespace then throw .unknownProduct
    let included ← CheckedInput.require .unknownMembership review.included
    let selected ← CheckedInput.require .unknownBinary review.selectedDll
    let debugBuild ← match review.configuration with
      | "Debug" => pure true
      | "Release" => pure false
      | _ => throw .unknownEdition
    if selected != (if debugBuild then d else p) then throw .differentBinary
    return ⟨included, debugBuild⟩
  meaning e := AspNetComponentContainsDebugBinary e.inventory
  decideMeaning e := decidable_of_iff _ e.contains_iff.symm

end CWE.BulletinBuild
