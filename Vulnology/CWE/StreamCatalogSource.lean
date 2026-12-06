import Vulnology.Theories.Material
import Vulnology.CWE.StreamFork
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.StreamFork.Catalog

structure Record where
  Name : String
  File : String
  Part : String
  Volume : String
  Kind : String
  Event : String
  deriving Lean.FromJson, BEq

structure Trial where
  Input : Record
  Eligible : Bool
  Notice : String
  Error : String
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  goVersion : String
  go_sha256 : String
  trials : List Trial
  deriving Lean.FromJson

structure Namespace where
  record : Record
  evidenceScope : String
  resolved : Option Bool
  special : Option Bool
  directlyListed : Option Bool
  deriving Lean.FromJson

structure Obligation where
  record : Record
  expectedSelection : Option Bool
  prevent : Option Bool
  detect : Option Bool
  completedUse : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  goVersion : String
  go_sha256 : String
  selected : Nat
  namespaceReview : Option Namespace
  obligation : Option Obligation
  deriving Lean.FromJson

inductive Error where
  | source | report | compiler | inventory | occurrence | unsupportedRecord | wrongBranch | missingNamespace
  | differentRecord | unobservedVolume | unknownResolution | unresolvedPart | unknownName | unknownDirectory
  | missingPolicy | unknownPrevention | unknownDetection | unknownUse | conflictingUse | unknownSelection | notSelection
  deriving DecidableEq

inductive Branch where | windows | hfs deriving BEq

private def inputs : List Record := [
  ⟨"record-a","edition","main","NTFS","default","selection"⟩,
  ⟨"record-b","edition","part-a","NTFS","named","selection"⟩,
  ⟨"record-b","edition","part-a","NTFS","named","completed"⟩,
  ⟨"record-c","folio","main","HFS+","ordinary","selection"⟩,
  ⟨"record-d","folio","main","HFS+","data fork","selection"⟩,
  ⟨"record-e","folio","art","HFS+","resource fork","selection"⟩,
  ⟨"record-e","folio","art","HFS+","resource fork","completed"⟩,
  ⟨"record-x","edition","part-x","unknown","ordinary","selection"⟩]

private def kind (r : Record) : Option Kind := match r.Volume,r.Kind with
  | "NTFS","default" => some .ntfsUnnamed
  | "NTFS","named" => some .ntfsNamed
  | "HFS+","ordinary" => some .ordinary
  | "HFS+","data fork" => some .hfsData
  | "HFS+","resource fork" => some .hfsResource
  | _,_ => none

private def expected (r : Record) : Trial := match kind r with
  | some .ntfsUnnamed | some .ordinary => ⟨r,r.Event == "selection","ordinary",""⟩
  | some .ntfsNamed => ⟨r,false,if r.Event == "completed" then "stream use recorded" else "stream selection refused",""⟩
  | some .hfsData | some .hfsResource => ⟨r,false,"fork requires separate review",""⟩
  | none => ⟨r,false,"","unrecognized volume and part"⟩

def inspect (b : Branch) (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-go-stream-catalog/1" || sr != "da0f170664a285f34c157cfa20f4c304920ced8cb13b742f4c17d7719a760291" ||
      r.sourceRevision != sr || a.scope.revision != sr || a.scope.language != "go" || r.entry != "screen" ||
      a.scope.callable != r.entry || r.bindings != ["e"] || !SourceByteSpan.identifier source 303 "screen" then throw .source
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
  if r.goVersion.isEmpty || !SourceDigest.isSha256 r.go_sha256 || (r.goVersion,r.go_sha256) != (a.goVersion,a.go_sha256) then throw .compiler
  if r.trials != inputs.map expected then throw .inventory
  let t ← CheckedInput.require .occurrence r.trials[a.selected]?
  let k ← CheckedInput.require .unsupportedRecord (kind t.Input)
  if (b == .windows) != (t.Input.Volume == "NTFS") then throw .wrongBranch
  let n ← CheckedInput.require .missingNamespace a.namespaceReview
  if n.record != t.Input then throw .differentRecord
  if n.evidenceScope != "reviewed normalized catalog" then throw .unobservedVolume
  let resolved ← CheckedInput.require .unknownResolution n.resolved
  if !resolved then throw .unresolvedPart
  let p ← CheckedInput.require .missingPolicy a.obligation
  if p.record != t.Input then throw .differentRecord
  let special ← CheckedInput.require .unknownName n.special
  let listed ← CheckedInput.require .unknownDirectory n.directlyListed
  let base : Assessment := ⟨t.Input.Name,some k,true,resolved,listed,special,none,none,none,none,none,none⟩
  match b with
  | .windows =>
    let prevent ← CheckedInput.require .unknownPrevention p.prevent
    let detect ← CheckedInput.require .unknownDetection p.detect
    let used ← CheckedInput.require .unknownUse p.completedUse
    if used != (t.Input.Event == "completed") then throw .conflictingUse
    let noticed := t.Notice == "stream use recorded"
    return {base with used := some used, prevent := some prevent, detect := some detect, detected := some noticed}
  | .hfs =>
    if t.Input.Event != "selection" then throw .notSelection
    let expectedSelection ← CheckedInput.require .unknownSelection p.expectedSelection
    return {base with handled := some t.Eligible, policy := some expectedSelection}

def windows : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect .windows
  meaning e := ImproperHandlingOfWindowsAlternateDataStreams e.model ()
  decideMeaning _ := inferInstance

def hfs : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect .hfs
  meaning e := ImproperHandlingOfHFSForkPaths e.model ()
  decideMeaning _ := inferInstance

end CWE.StreamFork.Catalog
