import Vulnology.CWE.TemporaryPermissionsScopedExecution
import Vulnology.CWE.FileStoreOperations

/-! Acquisition protocol and outer execution metadata. The original FileInfo
State owns all files/handles; standard ExceptT over StateM retains actual
commits on failure. No filesystem primitive or fallback is implemented here. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions
abbrev Resource := FileAccessRuntime.Resource
abbrev Environment := TemporaryPermissionsRuntime.Environment

inductive OpenIntent where
  | fileRead | fileWrite | fileReadWrite | directoryList
  deriving DecidableEq

def OpenIntent.actions : OpenIntent → List ModeAction
  | .fileRead | .directoryList => [.read]
  | .fileWrite => [.write]
  | .fileReadWrite => [.read, .write]

def OpenIntent.canRead : OpenIntent → Bool
  | .fileRead | .fileReadWrite => true
  | .fileWrite | .directoryList => false

structure Creation where
  directory : FileInformationRuntime.Path
  name : Nat
  id : Nat
  values : List Nat
  group : Option Nat
  scheme : Option ControlScheme
  requested : Option RequestedMode
  apiDefault : Option Mode
  umask : Option Mode
  deriving DecidableEq

inductive Command where
  | create (input : Creation)
  | open (path : FileInformationRuntime.Path) (number : Nat) (intent : OpenIntent)
  | read (number : Nat)
  | list (number : Nat)
  deriving DecidableEq

inductive CommandKind where
  | create | open | read | list
  deriving DecidableEq

def Command.kind : Command → CommandKind
  | .create _ => .create
  | .open _ _ _ => .open
  | .read _ => .read
  | .list _ => .list

inductive Probe where
  | parentDiscovery | fileRead
  deriving DecidableEq

inductive OperationOrigin where
  | source
  | creationProbe (probe : Probe)
  deriving DecidableEq

/-- Source policy failures are distinct from original lower/metadata failures. -/
inductive AdmissionFailure where
  | unintendedFileGrant (observer node : Nat) (action : ModeAction)
  | unintendedExposure (actor file directory : Nat)
      (exposure : TemporaryFileExposure ModeAction)
  deriving DecidableEq

/-- Prospective authority has no future Resource, Node, Artifact or actual effect. -/
inductive ProspectiveObservation where
  | fileGrant (observer node : Nat) (principalClass : PrincipalClass)
      (effective : Mode) (action : ModeAction) (intended : Bool)
  | exposure (actor file directory : Nat)
      (exposure : TemporaryFileExposure ModeAction) (intended : Bool)
  | parentBlocked (actor : Nat) (probe : Probe)
      (reason : TemporaryPermissionsRuntime.Failure)
  deriving DecidableEq

inductive Failure where
  | admission (reason : AdmissionFailure)
  | unknownStore | unknownEnvironment | unknownActor | unknownCreator | unknownObserver
  | unknownCreationGroup (node : Nat) | unknownCreationScheme (node : Nat)
  | creationMode (node : Nat) (reason : ModeError)
  | scoped (reason : TemporaryPermissionsRuntime.Failure)
  | store (reason : FileStoreOperations.Failure)
  | preexistingControl (node : Nat)
  | unknownCreationProvenance (node : Nat) | ambiguousCreationProvenance (node : Nat)
  | unknownOpenProvenance (number : Nat) | ambiguousOpenProvenance (number : Nat)
  | wrongOpenIntent (number : Nat) (actual required : OpenIntent)
  | inconsistentParent | inconsistentCreation | inconsistentOpenedHandle
  | inconsistentDiscovery | missingParentSearch | ambiguousParentSearch
  deriving DecidableEq

structure AcquisitionDecision where
  resource : Resource
  creationFrame : Nat
  acquisitionFrame : Nat
  permission : TemporaryPermissionsRuntime.PermissionObservation
  intended : Bool
  deriving DecidableEq

structure ExposureDecision where
  file : Resource
  directory : Resource
  creationFrame : Nat
  operationFrame : Nat
  actor : Nat
  directoryPermission : TemporaryPermissionsRuntime.PermissionObservation
  exposure : TemporaryFileExposure ModeAction
  intended : Bool
  deriving DecidableEq

inductive Effect where
  | planned (observation : ProspectiveObservation)
  | attempt (kind : CommandKind)
  | created (creator group : Nat) (file directory : Resource) (mode : CreationMode)
  | opened (resource : Resource) (handle : FileInformationRuntime.Handle)
      (intent : OpenIntent) (creationFrame : Option Nat)
  | read (origin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ReadObservation)
  | listed (origin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ListingObservation)
  | configured (decision : AcquisitionDecision)
  | exposed (decision : ExposureDecision)
  | blocked (probe : Probe) (reason : TemporaryPermissionsRuntime.Failure)
  | failed (reason : Failure)
  deriving DecidableEq

structure Snapshot where
  files : FileInformationRuntime.State
  environment : Environment
  version : Nat
  actor : Nat
  creator : Option Nat
  observer : Option Nat
  deriving DecidableEq

structure Frame where
  number : Nat
  command : Nat
  snapshot : Snapshot
  effect : Effect
  deriving DecidableEq

structure State where
  files : FileInformationRuntime.State
  environment : Environment
  version : Nat
  actor : Nat
  creator : Option Nat
  observer : Option Nat
  commandIndex : Nat
  frames : List Frame
  deriving DecidableEq

def State.snapshot (state : State) : Snapshot :=
  ⟨state.files, state.environment, state.version, state.actor, state.creator, state.observer⟩

abbrev Action := ExceptT Failure (StateM State)

def emit (effect : Effect) : Action Nat := do
  let state ← get
  let frame : Frame := ⟨state.frames.length, state.commandIndex, state.snapshot, effect⟩
  set {state with frames := state.frames ++ [frame]}
  pure frame.number

def checkedScope (value : Except TemporaryPermissionsRuntime.Failure Value) : Action Value :=
  liftExcept (value.mapError Failure.scoped)

def stored (value : Except FileStoreOperations.Failure Value) : Action Value :=
  liftExcept (value.mapError Failure.store)

def fileChecked (value : Except FileInformationRuntime.Failure Value) : Action Value :=
  checkedScope (TemporaryPermissionsRuntime.fromFile value)

def unique [DecidableEq Key] (missing ambiguous : Failure) (key : Key)
    (entries : List (Key × Value)) : Except Failure Value :=
  @CheckedInput.lookupUnique Failure Key Value
    ⟨fun left right => decide (left = right)⟩ missing ambiguous key entries

structure CreatedReceipt where
  frame : Nat
  creator : Nat
  group : Nat
  file : Resource
  directory : Resource
  mode : CreationMode
  deriving DecidableEq

def State.creations (state : State) : List CreatedReceipt :=
  state.frames.filterMap fun frame => match frame.effect with
    | .created creator group file directory mode =>
        some ⟨frame.number, creator, group, file, directory, mode⟩
    | _ => none

structure OpenedReceipt where
  frame : Nat
  resource : Resource
  handle : FileInformationRuntime.Handle
  intent : OpenIntent
  creationFrame : Option Nat
  deriving DecidableEq

def State.opens (state : State) : List OpenedReceipt :=
  state.frames.filterMap fun frame => match frame.effect with
    | .opened resource handle intent creationFrame =>
        some ⟨frame.number, resource, handle, intent, creationFrame⟩
    | _ => none

def creationReceipt (state : State) (resource : Resource) : Except Failure CreatedReceipt := do
  let receipt ← unique (.unknownCreationProvenance resource.node.id)
    (.ambiguousCreationProvenance resource.node.id) resource.node.id
    (state.creations.map fun receipt => (receipt.file.node.id, receipt))
  if receipt.file.node != resource.node then throw .inconsistentCreation
  pure receipt

def openedReceipt (state : State) (number : Nat) : Except Failure OpenedReceipt :=
  unique (.unknownOpenProvenance number) (.ambiguousOpenProvenance number) number
    (state.opens.map fun receipt => (receipt.handle.number, receipt))

structure Request where
  occurrence : Nat
  store : Option FileInformationRuntime.Store
  environment : Option Environment
  actor : Option Nat
  creator : Option Nat
  observer : Option Nat
  commands : List Command
  deriving DecidableEq

inductive Outcome where
  | done | error (reason : Failure)
  deriving DecidableEq

/-- Rejected input is retained as input, not materialized as a fabricated state. -/
inductive Result where
  | rejected (input : Request) (reason : Failure)
  | ran (state : State) (outcome : Outcome)
  deriving DecidableEq

def Result.frames : Result → List Frame
  | .rejected _ _ => []
  | .ran state _ => state.frames

def Result.committedState : Result → Option State
  | .rejected _ _ => none
  | .ran state _ => some state

theorem standard_error_transformer_retains_the_prior_state
    (reason : Failure) (state : State) :
    StateT.run (ExceptT.run (liftExcept (.error reason) : Action Unit)) state =
      (.error reason, state) := by
  rfl

end CWE.TemporaryFileExecution
