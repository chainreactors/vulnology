import Vulnology.Mod.StorageMediumRuntime
import Vulnology.CWE.StorageMediumHandling

/-! A model consumes an actual successful check in the exact complete or
partial evaluation. Historical snapshots remain immutable. Unrelated semantic
predicates are parameters rather than false/empty replacements for unknown
metadata. Physical observation/modification uses the same concrete primitives. -/
namespace CWE.StorageMediumRuntime

structure Admitted (request : Request) (focus : Focus) where
  state : State
  evaluated : (evaluate request).state = .ok state
  checked : Checked
  member : checked ∈ state.checks
  stored : checked.storage ∈ state.storage
  focused : checked.focus = focus

/-- Extract a checked record through bounds and actual execution evidence.
There is no partial indexing or default record when execution was rejected. -/
def Admitted.ofIndices (request : Request) (focus : Focus) (state : State)
    (evaluated : (evaluate request).state = .ok state)
    (checkIndex : Fin state.checks.length) (storageIndex : Fin state.storage.length)
    (recorded : state.checks[checkIndex.val].storage = state.storage[storageIndex.val])
    (focused : state.checks[checkIndex.val].focus = focus) : Admitted request focus where
  state := state
  evaluated := evaluated
  checked := state.checks[checkIndex.val]
  member := List.getElem_mem checkIndex.isLt
  stored := recorded.symm ▸ List.getElem_mem storageIndex.isLt
  focused := focused

abbrev Admitted.storage {request focus} (actual : Admitted request focus) := actual.checked.storage

def handling {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) : DataHandling Unit Nat Carrier Resource Unit :=
  handlingAtStorage actual.storage
    (fun _ => actual.checked ∈ actual.state.checks ∧ actual.storage ∈ actual.state.storage)
    (fun _ => actual.storage ∈ actual.state.storage) (fun _ => true) sensitive critical

def classified (context : Context) (value : Nat) : Prop := sensitivity context value = .ok true

def passwordModel {request} (actual : Admitted request .password)
    (sensitive critical : Nat → Prop) : StoredPasswords Unit Nat Carrier Resource Unit where
  handling := handling actual sensitive critical
  password := fun value => ∃ settings,
    validatePasswords request.context actual.storage.snapshot = .ok settings ∧
    ∃ setting ∈ settings, setting.current = value

abbrev Role := Unit → Resource → Prop
structure MediaRoles where
  file : Role
  disk : Role
  registry : Role
  memory : Role
  gui : Role
  executable : Role

/-- Only the checked medium is supplied by this interpretation. The five
unrelated media remain arbitrary. Consequently this selection does not imply
that file/executable or memory/GUI roles are disjoint. -/
def mediaModel {request focus} (actual : Admitted request focus)
    (other : MediaRoles) (critical : Nat → Prop) : StorageMedia Unit Nat Carrier Resource Unit where
  handling := handling actual (classified request.context) critical
  file := if focus = .file then fun _ resource => resource = actual.storage.resource ∧
    ∃ node, actual.storage.resource.key = .file node else other.file
  disk := other.disk
  registry := if focus = .registry then fun _ resource => resource = actual.storage.resource ∧
    registryRole request.context actual.storage = .ok () else other.registry
  memory := if focus = .memory then fun _ resource => resource = actual.storage.resource ∧
    ∃ address lifetime, actual.storage.resource.key = .memory address lifetime else other.memory
  gui := if focus = .gui then fun _ resource => resource = actual.storage.resource ∧
    widgetRole request.context actual.storage = .ok () else other.gui
  executable := if focus = .executable then fun _ resource => resource = actual.storage.resource ∧
    ∃ image, actual.checked.image = some image ∧ image.resource = resource else other.executable

structure NativeAdmitted (request : Request) extends Admitted request .nativeACL where
  mechanism : Mechanism
  native : checked.native = some mechanism

def nativeModel {request} (actual : NativeAdmitted request) (critical : Nat → Prop) :
    StorageMechanisms Unit Nat Carrier Resource Unit Mechanism where
  handling := handling actual.toAdmitted (classified request.context) critical
  mechanism := fun _ => actual.mechanism
  fileSystemOrDevice := fun mechanism => mechanism.kind = .filesystem ∨ mechanism.kind = .device
  builtInAccessControl := Mechanism.builtInAccessControl

def physicallyReadable (context : Context) (storage : Storage) : Prop :=
  ∃ actual raw after,
    rawRead context storage.site (machineAt storage.snapshot) = .ok (actual,raw) after ∧
    actual.key = storage.resource.key ∧ storage.handle ∈ actual.handles

def overwriteSnapshot (context : Context) (storage : Storage) : Except Failure World := do
  let actual ← locate context storage.snapshot storage.site
  let carriers ← actual.handles.mapM fun handle =>
    (StorageMediumOperations.decode storage.codec handle).mapError Failure.operation
  writeSite context storage.snapshot storage.site carriers

def effectivelyModifiable (context : Context) (storage : Storage) (actor : Nat) : Prop :=
  (capability context actor storage.resource.key .write = .ok true ∧
    ∃ after, overwriteSnapshot context storage = .ok after) ∨
  (capability context actor storage.resource.key .erase = .ok true ∧
    ∃ after, removeSite context storage.snapshot storage.site = .ok after)

def accessModel {request} (actual : Admitted request .access) (critical : Nat → Prop) :
    StorageAccessControl Unit Nat Carrier Resource Unit Nat where
  disclosure := {
    handling := handling actual (classified request.context) critical
    authorized := fun actor value => readPolicy request.context actor value = .ok true
    canObserve := fun actor location carrier =>
      location = .stored actual.storage.resource ∧ carrier = actual.storage.carrier ∧
      capability request.context actor actual.storage.resource.key .read = .ok true ∧
      physicallyReadable request.context actual.storage
    canRecover := fun actor carrier value => recoverCarrier request.context.knownKeys actor carrier = .ok (some value) }
  authorizedWrite := fun actor resource => writePolicy request.context actor resource.key = .ok true
  canWriteOrErase := fun actor resource => resource = actual.storage.resource ∧
    effectivelyModifiable request.context actual.storage actor

end CWE.StorageMediumRuntime
