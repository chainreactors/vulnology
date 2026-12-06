import Vulnology.CWE.FileAccessProperties
import Vulnology.CWE.FileStoreOperations

/-! Genuine full-Body backup copies and raw access over the one authoritative
file Store. The independent host supplies backup jobs and actual lower tables.
No disclosure Policy, second walker, allocator, or temporary-file environment is
constructed. Archive serialization is explicitly outside this frontend. -/
namespace CWE.BackupFileRuntime

abbrev Path := FileInformationRuntime.Path
abbrev Store := FileInformationRuntime.Store
abbrev Resource := FileAccessRuntime.Resource
abbrev Artifact := FileInformationRuntime.Artifact

structure BackupJob where
  producer : Nat
  source : Path
  deriving DecidableEq
structure Context where
  routes : List (Path × FileInformationRuntime.Route)
  capabilities : List ((Nat × Path × FileInformationRuntime.Access) × Bool)
  handlers : List (Path × FileInformationRuntime.Handler)
  writable : List (Path × Bool)
  jobs : List (Nat × BackupJob)
  containerIntent : List ((Nat × Path) × Bool)
  deriving DecidableEq
inductive Target where
  | directory (path : Path) | archive (path : Path)
  deriving DecidableEq
structure CopyRequest where
  reference : Nat
  job : Nat
  target : Target
  name : Nat
  node : Nat
  deriving DecidableEq
inductive Input where
  | copy (request : CopyRequest)
  | list (reference : Nat) (actor : Option Nat)
  | read (reference : Nat) (actor : Option Nat)
  deriving DecidableEq
inductive InputKind where
  | copy | list | read
  deriving DecidableEq
def Input.kind : Input → InputKind
  | .copy _ => .copy | .list _ _ => .list | .read _ _ => .read

inductive Failure where
  | file (reason : FileInformationRuntime.Failure)
  | store (reason : FileStoreOperations.Failure)
  | unknownContext | unknownCommands | unknownActor | unknownJob | ambiguousJob
  | duplicateReference | unknownReference | ambiguousReference | staleReference
  | inconsistentSource | inconsistentCopy | inconsistentResource | inconsistentObservation
  | unsupportedArchive | unknownContainerIntent | ambiguousContainerIntent
  | unknownFrame | notDirectoryObservation | ambiguousObservation
  deriving DecidableEq
inductive AccessOutcome where
  | obtained (artifact : Artifact)
  | blocked (reason : FileInformationRuntime.Failure)
  deriving DecidableEq
def accessOutcome : Except FileInformationRuntime.Failure Artifact → AccessOutcome
  | .ok artifact => .obtained artifact | .error reason => .blocked reason

structure CopyReceipt where
  reference : Nat
  jobId : Nat
  job : BackupJob
  source : Resource
  sourceRead : Artifact
  directory : Resource
  backup : Resource
  sourceArtifact : sourceRead = FileInformationRuntime.artifact source.snapshot ⟨source.path,source.node⟩
  bodyCopied : backup.node.body = sourceRead.body
  placement : FileAccessRuntime.directlyInside directory backup
  deriving DecidableEq
structure DirectoryReceipt where
  reference : Nat
  actor : Nat
  resource : Resource
  authorization : Bool
  outcome : AccessOutcome
  deriving DecidableEq
structure ReadReceipt where
  reference : Nat
  actor : Nat
  resource : Resource
  outcome : AccessOutcome
  deriving DecidableEq
inductive Trace where
  | attempt (occurrence : Nat)
  | stage (index : Nat) (kind : InputKind)
  | sourceRead (index : Nat) (actor : Nat) (resource : Resource) (outcome : AccessOutcome)
  | copyCommitted (index reference version : Nat)
  | copyReady (index : Nat) (receipt : CopyReceipt)
  | directory (index : Nat) (receipt : DirectoryReceipt)
  | content (index : Nat) (receipt : ReadReceipt)
  | completed (index : Nat) (kind : InputKind)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  store : Store
  version : Nat
  copies : List CopyReceipt
  pending : List Input
  failure : Option Failure
  trace : List Trace
  deriving DecidableEq

def initial (store : Store) : Machine := ⟨store,0,[],[],none,[]⟩
abbrev Action := EStateM Failure Machine

def emit (event : Trace) : Action Unit :=
  modify fun state => {state with trace := state.trace ++ [event]}
def fromFile (operation : Except FileInformationRuntime.Failure Value) : Action Value :=
  ofExcept (operation.mapError Failure.file)
def resource (version : Nat) (store : Store) (resolved : FileInformationRuntime.Resolved) : Resource :=
  ⟨version,store,resolved.canonical,resolved.node⟩
private def placementDecision (directory backup : Resource) :
    Decidable (FileAccessRuntime.directlyInside directory backup) := by
  letI : BEq FileInformationRuntime.Node := ⟨fun left right => decide (left = right)⟩
  letI : LawfulBEq FileInformationRuntime.Node :=
    ⟨of_decide_eq_true,of_decide_eq_self_eq_true _⟩
  unfold FileAccessRuntime.directlyInside
  infer_instance

def requireActor (actor : Option Nat) : Action Nat :=
  ofExcept (CheckedInput.require .unknownActor actor)
def finishAccess : AccessOutcome → Action Artifact
  | .obtained artifact => pure artifact | .blocked reason => throw (.file reason)

/-- The existing createFile is atomic. Once it returns a Store, publish it
before any receipt checks. A later failure retains that real copy and version. -/
def copy (context : Context) (index : Nat) (request : CopyRequest) : Action Unit := do
  let destination ← match request.target with
    | .directory path => pure path | .archive _ => throw .unsupportedArchive
  let before ← get
  if before.copies.any (fun receipt => receipt.reference == request.reference) then throw .duplicateReference
  let job ← ofExcept (CheckedInput.lookupUnique .unknownJob .ambiguousJob request.job context.jobs)
  let source ← fromFile (FileInformationRuntime.resolveWithRoutes context.routes before.store job.source)
  let origin := resource before.version before.store source
  let obtained := accessOutcome (FileInformationRuntime.rawReadWith context.capabilities context.handlers
    job.producer before.store source)
  emit (.sourceRead index job.producer origin obtained)
  let original ← finishAccess obtained
  if original != FileInformationRuntime.artifact before.store source then throw .inconsistentSource
  let parent ← fromFile (FileInformationRuntime.resolveWithRoutes context.routes before.store destination)
  let next ← ofExcept ((FileStoreOperations.createFile context.routes context.writable before.store
    destination request.name request.node original.body).mapError Failure.store)
  let active ← get
  set {active with store := next,version := active.version + 1}
  emit (.copyCommitted index request.reference (active.version + 1))
  let directory ← fromFile (FileInformationRuntime.resolveWithRoutes context.routes next parent.canonical)
  let backup ← fromFile (FileInformationRuntime.resolveWithRoutes context.routes next
    (parent.canonical ++ [request.name]))
  if directory != parent ∨ backup.canonical != parent.canonical ++ [request.name] ∨
      backup.node.id != request.node ∨ backup.node.parent != some parent.node.id ∨
      backup.node.name != request.name ∨ backup.node.body != original.body then
    throw .inconsistentCopy
  let directoryResource := resource (active.version + 1) next directory
  let backupResource := resource (active.version + 1) next backup
  letI := placementDecision directoryResource backupResource
  if sound : original = FileInformationRuntime.artifact origin.snapshot ⟨origin.path,origin.node⟩ ∧
      backupResource.node.body = original.body ∧
      FileAccessRuntime.directlyInside directoryResource backupResource then do
    let receipt : CopyReceipt := ⟨request.reference,request.job,job,origin,original,
      directoryResource,backupResource,sound.1,sound.2.1,sound.2.2⟩
    let committed ← get
    set {committed with copies := committed.copies ++ [receipt]}
    emit (.copyReady index receipt)
  else throw .inconsistentCopy

/-- A reference is valid only at its original committed Store/version, and the
actual canonical nodes are re-resolved. A later mutation never silently rebases
an old receipt or recognizes a re-created same-name/same-ID node as its copy. -/
def held (context : Context) (reference : Nat) : Action CopyReceipt := do
  let state ← get
  let receipt ← ofExcept (CheckedInput.lookupUnique .unknownReference .ambiguousReference reference
    (state.copies.map fun entry => (entry.reference,entry)))
  if state.version != receipt.backup.version ∨ state.store != receipt.backup.snapshot ∨
      receipt.directory.version != receipt.backup.version ∨ receipt.directory.snapshot != receipt.backup.snapshot then
    throw .staleReference
  let parent ← fromFile (FileInformationRuntime.resolveWithRoutes context.routes state.store receipt.directory.path)
  let target ← fromFile (FileInformationRuntime.resolveWithRoutes context.routes state.store receipt.backup.path)
  if resource state.version state.store parent != receipt.directory ∨
      resource state.version state.store target != receipt.backup then throw .inconsistentResource
  if parent.node.body != .directory then throw (.file .notDirectory)
  pure receipt

/-- Intent is independent of actual capability and is frozen in the receipt.
A denied raw access is logged exactly before its original typed error escapes. -/
def listDirectory (context : Context) (index reference : Nat) (availableActor : Option Nat) : Action Unit := do
  let actor ← requireActor availableActor
  let receipt ← held context reference
  let authorization ← ofExcept (CheckedInput.lookupUnique .unknownContainerIntent .ambiguousContainerIntent
    (actor,receipt.directory.path) context.containerIntent)
  let state ← get
  let target : FileInformationRuntime.Resolved := ⟨receipt.directory.path,receipt.directory.node⟩
  let obtained := accessOutcome (FileInformationRuntime.rawListWith context.capabilities actor state.store target)
  emit (.directory index ⟨reference,actor,receipt.directory,authorization,obtained⟩)
  let _ ← finishAccess obtained
  pure ()

/-- Reading backup contents does not stand in for access to its container and
does not assert independent file/information authorization or sensitivity. -/
def readBackup (context : Context) (index reference : Nat) (availableActor : Option Nat) : Action Unit := do
  let actor ← requireActor availableActor
  let receipt ← held context reference
  let state ← get
  let target : FileInformationRuntime.Resolved := ⟨receipt.backup.path,receipt.backup.node⟩
  let obtained := accessOutcome (FileInformationRuntime.rawReadWith context.capabilities context.handlers
    actor state.store target)
  emit (.content index ⟨reference,actor,receipt.backup,obtained⟩)
  let _ ← finishAccess obtained
  pure ()

end CWE.BackupFileRuntime
