import Vulnology.CWE.TemporaryPermissionsScopedExecution
import Vulnology.CWE.FileStoreOperations
import Vulnology.CWE.TemporaryPermissionsAcquisition

/-! Task-specific outer sequencing over the original finite filesystem.
ExceptT over StateM retains real earlier commits; List.forM stops the suffix.
Creation probes are labeled separately from source-explicit read/list actions. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

def atPath (path : FileInformationRuntime.Path) : Action Resource := do
  let state ← get
  checkedScope (TemporaryPermissionsRuntime.resolveResource
    state.environment state.version state.files.store path)

def heldResource (number : Nat) : Action Resource := do
  let state ← get
  let held ← fileChecked (FileInformationRuntime.held state.files number)
  pure ⟨state.version, state.files.store, held.canonical, held.node⟩

def actualParent (file : Resource) : Action Resource := do
  let parentId ← liftExcept (CheckedInput.require Failure.inconsistentParent file.node.parent)
  if file.path.isEmpty then throw .inconsistentParent
  let parent ← atPath (file.path.take (file.path.length - 1))
  if parent.node.id != parentId || parent.node.body != .directory then
    throw .inconsistentParent
  pure parent

def retainRead (origin : OperationOrigin)
    (observation : TemporaryPermissionsRuntime.ReadObservation) : Action Nat := do
  modify fun state => {state with files := {state.files with
    trace := state.files.trace ++ [.read observation.permission.actor observation.artifact]}}
  emit (.read origin observation)

def retainListing (origin : OperationOrigin)
    (observation : TemporaryPermissionsRuntime.ListingObservation) : Action Nat := do
  modify fun state => {state with files := {state.files with
    trace := state.files.trace ++ [.listed observation.permission.actor observation.artifact]}}
  emit (.listed origin observation)

/-- One original creation receipt is checked against the returned listing.
The caller supplies the environment captured once before the original loop. -/
def observeDiscoveryReceipt (environment : Environment) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (receipt : CreatedReceipt) : Action PUnit := do
  let observer := observation.permission.actor
  let children := FileAccessRuntime.children observation.directory
  if receipt.file.node.parent = some observation.directory.node.id then
    let file ← liftExcept (unique .inconsistentDiscovery .inconsistentDiscovery receipt.file.node.id
      (children.map fun child => (child.node.id, child)))
    if file.node != receipt.file.node || receipt.directory.node.id != observation.directory.node.id then
      throw .inconsistentDiscovery
    if !(observation.artifact.values.contains file.node.name) then throw .inconsistentDiscovery
    let intended ← checkedScope (TemporaryPermissionsRuntime.intendedExposure
      environment observer file .existence)
    let _ ← emit (.exposed ⟨file, observation.directory, receipt.frame, operationFrame,
      observer, observation.permission, .existence, intended⟩)

/-- Join actual source creation receipts with actual returned directory children.
Ordinary initial siblings supply no temporary provenance. Unknown intent fails
after the already retained real listing and earlier checked exposures. -/
def observeDiscovery (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation) : Action Unit := do
  let state ← get
  state.creations.forM (observeDiscoveryReceipt state.environment operationFrame observation)

def observeRead (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ReadObservation) : Action Unit := do
  let state ← get
  let observer := observation.permission.actor
  let receipt ← liftExcept (creationReceipt state observation.resource)
  let parent ← actualParent observation.resource
  let permission ← liftExcept (unique .missingParentSearch .ambiguousParentSearch parent
    (observation.ancestors.map fun ancestor => (ancestor.resource, ancestor.permission)))
  checkedScope (TemporaryPermissionsRuntime.requireGrant permission)
  let intended ← checkedScope (TemporaryPermissionsRuntime.intendedExposure
    state.environment observer observation.resource (.access .read))
  let _ ← emit (.exposed ⟨observation.resource, parent, receipt.frame, operationFrame,
    observer, permission, .access .read, intended⟩)
  pure ()

def probeDiscovery (directory : Resource) : Action Unit := do
  let state ← get
  let observer ← liftExcept (CheckedInput.require Failure.unknownObserver state.observer)
  match TemporaryPermissionsRuntime.listDirectory state.environment observer directory with
  | .error (.denied actor node action) =>
      let _ ← emit (.blocked .parentDiscovery (.denied actor node action))
      pure ()
  | .error reason => throw (.scoped reason)
  | .ok observation =>
      let operation ← retainListing (.creationProbe .parentDiscovery) observation
      observeDiscovery operation observation

def probeRead (file : Resource) : Action Unit := do
  let state ← get
  let observer ← liftExcept (CheckedInput.require Failure.unknownObserver state.observer)
  match TemporaryPermissionsRuntime.readFile state.environment observer file with
  | .error (.denied actor node action) =>
      let _ ← emit (.blocked .fileRead (.denied actor node action))
      pure ()
  | .error reason => throw (.scoped reason)
  | .ok observation =>
      let operation ← retainRead (.creationProbe .fileRead) observation
      observeRead operation observation

/-- A read-only packet constructed at the checked preparation boundary.
There is no public commit accepting a caller-manufactured packet. -/
structure CreationContext where
  creator : Nat
  group : Nat
  directory : Resource
  mode : CreationMode
  scheme : ControlScheme
  parentWrite : TemporaryPermissionsRuntime.PermissionObservation
  deriving DecidableEq

/-- Preparation and commit share this one body. Only the guard is injected;
the packet is constructed internally after every original prerequisite, and
only this continuation can invoke the original helper/commit/probes. A public
actual-run seal never accepts a caller-supplied admission function. -/
def createWithAdmission (admission : Creation → CreationContext → Action Unit)
    (input : Creation) : Action Unit := do
  let state ← get
  let creator ← liftExcept (CheckedInput.require Failure.unknownCreator state.creator)
  let parent ← atPath input.directory
  if parent.node.body != .directory then throw (.scoped (.file .notDirectory))
  let scheme ← liftExcept (CheckedInput.require (Failure.unknownCreationScheme input.id) input.scheme)
  let mode ← liftExcept ((creationMode scheme input.requested input.apiDefault input.umask).mapError
    (Failure.creationMode input.id))
  let group ← liftExcept (CheckedInput.require (Failure.unknownCreationGroup input.id) input.group)
  let _ ← checkedScope (TemporaryPermissionsRuntime.searchAncestors state.environment creator parent)
  let search ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
    state.environment creator parent .searchOrExecute)
  checkedScope (TemporaryPermissionsRuntime.requireGrant search)
  let write ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
    state.environment creator parent .write)
  checkedScope (TemporaryPermissionsRuntime.requireGrant write)
  if state.environment.controls.any (fun entry => entry.1 == input.id) then
    throw (.preexistingControl input.id)
  admission input ⟨creator, group, parent, mode, scheme, write⟩
  let next ← stored (FileStoreOperations.createFile state.environment.routes
    [(parent.path, write.granted)] state.files.store input.directory input.name input.id (.data input.values))
  let control : TemporaryPermissionsRuntime.NodeControl :=
    ⟨some scheme, some mode.effective, some creator, some group⟩
  modify fun current => {current with
    files := {current.files with store := next}
    environment := {current.environment with
      controls := current.environment.controls ++ [(input.id, control)]}
    version := current.version + 1}
  let file ← atPath (parent.path ++ [input.name])
  let actualDirectory ← atPath parent.path
  if file.node.id != input.id || file.node.parent != some actualDirectory.node.id then
    throw .inconsistentCreation
  let _ ← emit (.created creator group file actualDirectory mode)
  probeDiscovery actualDirectory
  probeRead file

def createTemporary (input : Creation) : Action Unit :=
  createWithAdmission (fun _ _ => pure ()) input

def openPolicy (environment : Environment) (actor : Nat)
    (path : FileInformationRuntime.Path) (allowed : Bool) : FileInformationRuntime.Policy :=
  { routes := environment.routes
    capabilities := [((actor, path, .open), allowed)]
    writable := []
    sensitivity := []
    informationAuthorization := []
    containerAuthorization := []
    intendedSourceAccess := []
    handlers := []
    documentRoot := none }

/-- Inspect one original mode action using the environment captured by the
caller. A denied grant is skipped; a known false intent remains diagnostic data. -/
def observeAcquisitionAction (environment : Environment) (observer : Nat)
    (file : Resource) (creation acquisition : Nat) (action : ModeAction) : Action PUnit := do
  let permission ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
    environment observer file action)
  if permission.granted then
    let intended ← checkedScope (TemporaryPermissionsRuntime.intendedFileAction
      environment observer file action)
    let _ ← emit (.configured ⟨file, creation, acquisition, permission, intended⟩)

def observeAcquisition (file : Resource) (creation acquisition : Nat) : Action Unit := do
  let state ← get
  let observer ← liftExcept (CheckedInput.require Failure.unknownObserver state.observer)
  for action in [ModeAction.read, ModeAction.write] do
    observeAcquisitionAction state.environment observer file creation acquisition action

def openResource (path : FileInformationRuntime.Path) (number : Nat) (intent : OpenIntent) :
    Action Unit := do
  let state ← get
  let resource ← atPath path
  let creation ← if intent = .directoryList then do
      if resource.node.body != .directory then throw (.scoped (.file .notDirectory))
      pure none
    else do
      match resource.node.body with
      | .directory => throw (.scoped (.file .notFile))
      | .source _ => throw (.scoped .unsupportedSourceBody)
      | .data _ => pure ()
      let receipt ← liftExcept (creationReceipt state resource)
      pure (some receipt.frame)
  let _ ← checkedScope (TemporaryPermissionsRuntime.searchAncestors state.environment state.actor resource)
  let permissions ← intent.actions.mapM fun action => do
    let permission ← checkedScope (TemporaryPermissionsRuntime.configuredPermission
      state.environment state.actor resource action)
    checkedScope (TemporaryPermissionsRuntime.requireGrant permission)
    pure permission
  let policy := openPolicy state.environment state.actor resource.path
    (permissions.all TemporaryPermissionsRuntime.PermissionObservation.granted)
  let files ← fileChecked (FileInformationRuntime.step false policy state.actor state.files (.open path number))
  modify fun current => {current with files}
  let handle ← fileChecked (FileInformationRuntime.unique .unknownHandle .ambiguousHandle number
    (files.handles.map fun handle => (handle.number, handle)))
  if handle.path != resource.path || handle.node != resource.node.id then
    throw .inconsistentOpenedHandle
  let acquisition ← emit (.opened resource handle intent creation)
  match creation with
  | none => pure ()
  | some origin => observeAcquisition resource origin acquisition

def readHandle (number : Nat) : Action Unit := do
  let state ← get
  let file ← heldResource number
  let opened ← liftExcept (openedReceipt state number)
  if !opened.intent.canRead then throw (.wrongOpenIntent number opened.intent .fileRead)
  let observation ← checkedScope (TemporaryPermissionsRuntime.readFile state.environment state.actor file)
  let operation ← retainRead .source observation
  observeRead operation observation

def listHandle (number : Nat) : Action Unit := do
  let state ← get
  let directory ← heldResource number
  let opened ← liftExcept (openedReceipt state number)
  if opened.intent ≠ .directoryList then
    throw (.wrongOpenIntent number opened.intent .directoryList)
  let observation ← checkedScope (TemporaryPermissionsRuntime.listDirectory
    state.environment state.actor directory)
  let operation ← retainListing .source observation
  observeDiscovery operation observation

def command : Command → Action Unit
  | .create input => createTemporary input
  | .open path number intent => openResource path number intent
  | .read number => readHandle number
  | .list number => listHandle number

/-- Shared sequencing; public actual evidence binds a fixed canonical dispatch. -/
def programUsing (dispatch : Command → Action Unit) (commands : List Command) : Action Unit := do
  for next in commands do
    let _ ← emit (.attempt next.kind)
    dispatch next
    modify fun state => {state with commandIndex := state.commandIndex + 1}

def program (commands : List Command) : Action Unit :=
  programUsing command commands

def initial (store : FileInformationRuntime.Store) (environment : Environment)
    (actor : Nat) (creator observer : Option Nat) : State :=
  ⟨FileInformationRuntime.initial store, environment, 0, actor, creator, observer, 0, []⟩

def finish (state : State) (reason : Failure) : State :=
  {state with frames := state.frames ++
    [⟨state.frames.length, state.commandIndex, state.snapshot, .failed reason⟩]}

/-- Shared request admission and first-failure retention, with no alternate State. -/
def evaluateUsing (dispatch : Command → Action Unit) (request : Request) : Result :=
  match request.store, request.environment, request.actor with
  | none, _, _ => .rejected request .unknownStore
  | some _, none, _ => .rejected request .unknownEnvironment
  | some _, some _, none => .rejected request .unknownActor
  | some store, some environment, some actor =>
      let started := initial store environment actor request.creator request.observer
      let (outcome, state) := StateT.run (ExceptT.run (programUsing dispatch request.commands)) started
      match outcome with
      | .ok () => .ran state .done
      | .error reason => .ran (finish state reason) (.error reason)

def evaluate (request : Request) : Result :=
  evaluateUsing command request

end CWE.TemporaryFileExecution
