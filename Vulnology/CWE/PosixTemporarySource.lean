import Vulnology.Theories.Material
import Vulnology.Mod.TemporaryPermissionsModel
import Vulnology.CWE.TemporaryPermissionsMode
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.TemporaryPermissions.Posix

structure Metadata where
  device : Nat
  inode : Nat
  owner : Nat
  mode : Nat
  deriving DecidableEq, Lean.FromJson

abbrev Metadata.node (m : Metadata) := (m.device, m.inode)

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  actor : Nat
  name : String
  requestedMode : Nat
  createSite : Nat
  listSite : Nat
  directory : Metadata
  opened : Metadata
  names : List String
  listedDirectory : Metadata
  entry : Metadata
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  name : String
  ownerRead : Option Bool
  ownerDiscovery : Option Bool
  deriving Lean.FromJson

abbrev Report.LinkedListing (r : Report) : Prop :=
  r.directory.node = r.listedDirectory.node ∧ r.opened.node = r.entry.node ∧ r.name ∈ r.names

inductive Check where
  | fileRead | discovery

structure Observation (kind : Check) where
  report : Report
  granted : Bool
  allowed : Bool

inductive Error where
  | wrongFormat | differentSource | differentInterpreter | wrongSite | differentName
  | differentObject | differentOwner | unsupportedMode | directoryReadUnconfirmed | missingIntent
  deriving DecidableEq

def Metadata.ownerBit (m : Metadata) (actor : Nat) (action : ModeAction) : Except Error Bool := do
  if actor != m.owner then throw .differentOwner
  if m.mode >= 512 then throw .unsupportedMode
  let mode ← (Mode.fromOctalDigits (m.mode / 64) (m.mode / 8 % 8) (m.mode % 8)).mapError
    (fun _ => Error.unsupportedMode)
  (mode.permitsActor actor m.owner none action).mapError (fun _ => .differentOwner)

def bindCreation (r : Report) (source revision : String) (p : Policy) : Except Error Unit := do
  if r.format != "witness-python-posix-temporary/1" then throw .wrongFormat
  if !SourceDigest.isSha256 revision || r.source_sha256 != revision || p.source_sha256 != revision then
    throw .differentSource
  if !SourceDigest.isSha256 p.python_sha256 || r.python_sha256 != p.python_sha256 then throw .differentInterpreter
  if !SourceByteSpan.identifier source r.createSite "open" then throw .wrongSite
  if r.name.isEmpty || r.name != p.name then throw .differentName
  if r.directory.node == r.opened.node then throw .differentObject
  return ()

def inspect (kind : Check) (r : Report) (source revision : String) (p : Policy) :
    Except Error (Observation kind) := do
  bindCreation r source revision p
  match kind with
  | .fileRead =>
    if r.requestedMode >= 512 then throw .unsupportedMode
    let read ← r.opened.ownerBit r.actor .read
    let some allowed := p.ownerRead | throw .missingIntent
    return ⟨r, read, allowed⟩
  | .discovery =>
    if r.createSite >= r.listSite || !SourceByteSpan.identifier source r.listSite "listdir" then throw .wrongSite
    if !decide r.LinkedListing then throw .differentObject
    let read ← r.listedDirectory.ownerBit r.actor .read
    if !read then throw .directoryReadUnconfirmed
    let some allowed := p.ownerDiscovery | throw .missingIntent
    return ⟨r, read, allowed⟩

abbrev Node := Nat × Nat
abbrev Intent := Unit → Nat → Node → ModeAction → Prop

/-- Each model is indexed by one captured occurrence. The POSIX permission
considered here is the owner's read bit on the indicated object. -/
private abbrev assignment (r : Report) (target : Node) (operation : ModeAction) (granted : Bool) (intent : Intent) :
    PermissionAssignment Unit Nat Node ModeAction where
  inScope _ := True
  occurred _ := True
  target _ := target
  phase _ := .runtime
  actual _ actor node action := actor = r.actor ∧ node = target ∧ action = operation ∧ granted = true
  intended := intent

abbrev Observation.file (o : Observation .fileRead) : TemporaryFilePermissions Unit Nat Node ModeAction where
  assignment := assignment o.report o.report.opened.node .read o.granted (fun _ _ _ _ => o.allowed = true)
  temporaryFile _ node := node = o.report.opened.node
  acquired _ node := node = o.report.opened.node
  fileRelevantAction := (· = .read)

/-- One operation on the parent enables one kind of exposure of the child.
The source-specific constructor supplies the evidence for that operation. -/
structure DirectoryObservation where
  report : Report
  action : ModeAction
  exposure : TemporaryFileExposure ModeAction
  granted : Bool
  allowed : Bool
  enabled : Prop

abbrev DirectoryObservation.model (o : DirectoryObservation) (directoryIntent : Intent) :
    TemporaryDirectoryPermissions Unit Nat Node ModeAction ModeAction where
  control := assignment o.report o.report.directory.node o.action o.granted directoryIntent
  file _ := o.report.opened.node
  temporaryFile _ node := node = o.report.opened.node
  createdIn _ file dir := file = o.report.opened.node ∧ dir = o.report.directory.node
  directoryEnables _ actor dir file action exp := actor = o.report.actor ∧ dir = o.report.directory.node ∧
    file = o.report.opened.node ∧ action = o.action ∧ exp = o.exposure ∧ o.enabled
  exposureIntent _ actor file exp :=
    if actor = o.report.actor ∧ file = o.report.opened.node ∧ exp = o.exposure then some o.allowed else none

abbrev Observation.listing (o : Observation .discovery) : DirectoryObservation :=
  ⟨o.report, .read, .existence, o.granted, o.allowed, o.report.LinkedListing⟩

abbrev Observation.parent (o : Observation .discovery) := o.listing.model

theorem file_iff (o : Observation .fileRead) :
    InsecureTemporaryFilePermissions o.file () ↔ o.granted = true ∧ o.allowed = false := by
  constructor
  · rintro ⟨actor, action, _, _, _, _, _, ⟨_, _, _, grant⟩, unintended⟩
    exact ⟨grant, by simpa [Observation.file, assignment] using unintended⟩
  · rintro ⟨grant, denied⟩
    exact ⟨o.report.actor, .read, trivial, trivial, rfl, rfl, rfl, ⟨rfl, rfl, rfl, grant⟩,
      by simp [Observation.file, assignment, denied]⟩

theorem DirectoryObservation.insecure_iff (o : DirectoryObservation) (intent : Intent) :
    InsecureTemporaryDirectoryPermissions (o.model intent) () ↔
      o.granted = true ∧ o.enabled ∧ o.allowed = false := by
  constructor
  · rintro ⟨actor, action, exp, _, _, _, _, ⟨_, _, _, grant⟩, ⟨rfl, _, _, rfl, rfl, linked⟩, denied⟩
    exact ⟨grant, linked, by simpa [DirectoryObservation.model] using denied⟩
  · rintro ⟨grant, linked, denied⟩
    exact ⟨o.report.actor, o.action, o.exposure, trivial, trivial, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, grant⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, linked⟩, by simp [DirectoryObservation.model, denied]⟩

theorem discovery_iff (o : Observation .discovery) (intent : Intent) :
    InsecureTemporaryDirectoryPermissions (o.parent intent) () ↔
      o.granted = true ∧ o.report.LinkedListing ∧ o.allowed = false :=
  o.listing.insecure_iff intent

theorem listing_does_not_witness_file_access (o : Observation .discovery) (intent : Intent) (actor action access) :
    ¬ (o.parent intent).InsecureExposure () actor action (.access access) := by
  rintro ⟨_, _, _, _, _, ⟨_, _, _, _, imposs, _⟩, _⟩
  cases imposs

end CWE.TemporaryPermissions.Posix
