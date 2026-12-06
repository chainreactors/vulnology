import Vulnology.Theories.Material
import Vulnology.CWE.PosixTemporarySource

namespace CWE.TemporaryPermissions.Posix

structure DeniedOpen where
  name : String
  error : String
  deriving Lean.FromJson

structure Read where
  reader_sha256 : String
  actor : Nat
  name : String
  parent : Metadata
  opened : Metadata
  openSite : Nat
  readSite : Nat
  written : String
  received : String
  withoutSearch : Metadata
  deniedOpen : DeniedOpen
  restoredParent : Metadata
  deriving Lean.FromJson

structure ReadReport extends Report where
  read : Read
  deriving Lean.FromJson

structure ReadPolicy extends Policy where
  reader_sha256 : String
  ownerFileAccess : Option Bool
  deriving Lean.FromJson

inductive ReadError where
  | binding (reason : Error)
  | differentReader | wrongReaderSite | differentOperation | differentData | unconfirmedPermission | unconfirmedSearchControl
  deriving DecidableEq

abbrev ReadReport.SameTarget (r : ReadReport) : Prop :=
  r.actor = r.read.actor ∧ r.name = r.read.name ∧ r.directory.node = r.read.parent.node ∧
    r.opened.node = r.read.opened.node

abbrev Read.ReturnedMarker (r : Read) : Prop := r.written = "42" ∧ r.received = r.written

abbrev Read.BlockedWithoutSearch (r : Read) : Prop :=
  r.withoutSearch = { r.parent with mode := r.parent.mode - 64 } ∧
    r.deniedOpen.name = r.name ∧ r.deniedOpen.error = "EACCES" ∧ r.restoredParent = r.parent

abbrev ReadReport.LinkedRead (r : ReadReport) : Prop :=
  r.SameTarget ∧ r.read.ReturnedMarker ∧ r.read.BlockedWithoutSearch

abbrev ReadReport.observation (r : ReadReport) (allowed : Bool) : DirectoryObservation :=
  ⟨r.toReport, .searchOrExecute, .access .read, true, allowed, r.LinkedRead⟩

def inspectRead (r : ReadReport) (source revision reader readerRevision : String) (p : ReadPolicy) :
    Except ReadError DirectoryObservation := do
  (bindCreation r.toReport source revision p.toPolicy).mapError .binding
  if !SourceDigest.isSha256 readerRevision || r.read.reader_sha256 != readerRevision ||
      p.reader_sha256 != readerRevision then throw .differentReader
  if r.read.openSite >= r.read.readSite || !SourceByteSpan.identifier reader r.read.openSite "open" ||
      !SourceByteSpan.identifier reader r.read.readSite "read" then throw .wrongReaderSite
  if !decide r.SameTarget then throw .differentOperation
  if !decide r.read.ReturnedMarker then throw .differentData
  let search ← (r.read.parent.ownerBit r.actor .searchOrExecute).mapError .binding
  let read ← (r.read.opened.ownerBit r.actor .read).mapError .binding
  if !search || !read then throw .unconfirmedPermission
  if !decide r.read.BlockedWithoutSearch then throw .unconfirmedSearchControl
  let some allowed := p.ownerFileAccess | throw (.binding .missingIntent)
  return r.observation allowed

/-- The observed child read supplies the access arm even under an independently
approved directory policy. Its positive witness keeps the exact kind of exposure. -/
theorem access_iff (r : ReadReport) (allowed : Bool) (intent : Intent) :
    ((r.observation allowed).model intent).InsecureExposure () r.actor .searchOrExecute (.access .read) ↔
      r.LinkedRead ∧ allowed = false := by
  constructor
  · rintro ⟨_, _, _, _, _, ⟨_, _, _, _, _, linked⟩, denied⟩
    exact ⟨linked, by simpa [ReadReport.observation, DirectoryObservation.model] using denied⟩
  · rintro ⟨linked, denied⟩
    exact ⟨trivial, trivial, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, linked⟩, by simp [ReadReport.observation, DirectoryObservation.model, denied]⟩

end CWE.TemporaryPermissions.Posix
