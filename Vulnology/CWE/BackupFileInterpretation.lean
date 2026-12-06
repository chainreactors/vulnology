import Vulnology.CWE.BackupFileRuntime
import Vulnology.CWE.BackupFileModel

/-! Public views inspect one exact frame and its actual after-store, version
and original independent intent. Unknown raw failures remain retained errors.
A previous frame's access or authority never supplies this observation. -/
namespace CWE.BackupFileRuntime

structure ObservationKey where
  frame : Nat
  step : Nat
  deriving DecidableEq
structure Observation where
  key : ObservationKey
  frame : Frame
  copy : CopyReceipt
  directory : DirectoryReceipt
  deriving DecidableEq

def directoryAt (events : List Trace) (step : Nat) : List DirectoryReceipt :=
  events.filterMap fun event => match event with
    | .directory index receipt => if index = step then some receipt else none
    | _ => none

private def inspectDirectory (execution : ActualRun) (key : ObservationKey) : Except Failure Observation := do
  let frame ← CheckedInput.require .unknownFrame execution.frames[key.frame]?
  let directory ← match directoryAt frame.events key.step with
    | [] => throw .notDirectoryObservation
    | [receipt] => pure receipt
    | _ => throw .ambiguousObservation
  let receipt ← CheckedInput.lookupUnique .unknownReference .ambiguousReference directory.reference
    (frame.after.state.copies.map fun entry => (entry.reference,entry))
  if receipt.backup.version != frame.after.state.version ∨
      receipt.backup.snapshot != frame.after.state.store ∨
      receipt.directory.version != frame.after.state.version ∨
      receipt.directory.snapshot != frame.after.state.store then throw .staleReference
  if directory.resource != receipt.directory then throw .inconsistentObservation
  let context ← CheckedInput.require .unknownContext frame.invocation.available
  let authorization ← CheckedInput.lookupUnique .unknownContainerIntent .ambiguousContainerIntent
    (directory.actor,directory.resource.path) context.containerIntent
  if authorization != directory.authorization then throw .inconsistentObservation
  match directory.outcome with
  | .blocked .denied => pure ()
  | .blocked reason => throw (.file reason)
  | .obtained artifact =>
      let target : FileInformationRuntime.Resolved := ⟨directory.resource.path,directory.resource.node⟩
      if artifact != FileInformationRuntime.artifact frame.after.state.store target then
        throw .inconsistentObservation
      if !(artifact.values.contains receipt.backup.node.name) then throw .inconsistentObservation
  pure ⟨key,frame,receipt,directory⟩

def atObservation (observation : Observation) (frame : Nat) : Prop :=
  frame = observation.key.frame

private def placementModel (observation : Observation) : BackupPlacement Nat Resource Resource Resource Nat where
  backupOf := fun frame backup origin => atObservation observation frame ∧
    backup = observation.copy.backup ∧ origin = observation.copy.source
  containerKind := fun frame container kind => atObservation observation frame ∧
    container = observation.copy.directory ∧ kind = .directory
  storedIn := fun frame backup container => atObservation observation frame ∧
    backup = observation.copy.backup ∧ container = observation.copy.directory ∧
    FileAccessRuntime.directlyInside container backup
  accessible := fun frame container actor => atObservation observation frame ∧
    container = observation.directory.resource ∧ actor = observation.directory.actor ∧
    ∃ artifact, observation.directory.outcome = .obtained artifact
  authorization := fun frame actor container =>
    if frame = observation.key.frame ∧ actor = observation.directory.actor ∧
        container = observation.directory.resource then some observation.directory.authorization else none

def contentMatches (observation : Observation) (receipt : ReadReceipt) : Bool :=
  decide (receipt.reference = observation.copy.reference ∧
    receipt.actor = observation.directory.actor ∧ receipt.resource = observation.copy.backup)

private def checkContentFailures (observation : Observation) : Except Failure Unit := do
  for event in observation.frame.events do
    match event with
    | .content _ receipt =>
        if contentMatches observation receipt then
          match receipt.outcome with
          | .obtained _ | .blocked .denied | .blocked .sourceProtected => pure ()
          | .blocked reason => throw (.file reason)
    | _ => pure ()

private def contentModel (observation : Observation) : BackupContentAccess Nat Resource Resource Resource Nat where
  placement := placementModel observation
  contentRead := fun frame backup actor => atObservation observation frame ∧
    backup = observation.copy.backup ∧ actor = observation.directory.actor ∧
    ∃ index receipt artifact,
      .content index receipt ∈ observation.frame.events ∧
      contentMatches observation receipt = true ∧ receipt.outcome = .obtained artifact

inductive Inspection where
  | literal | contents
  deriving DecidableEq
structure Diagnostic where
  inspection : Inspection
  key : ObservationKey
  reason : Failure
  deriving DecidableEq
private def recordInspection (inspection : Inspection) (key : ObservationKey)
    (result : Except Failure Value) (history : List Diagnostic) : Except Failure Value × List Diagnostic :=
  (result,match result with | .ok _ => history | .error reason => history ++ [⟨inspection,key,reason⟩])

private def literalView (execution : ActualRun) (key : ObservationKey) :
    Except Failure (BackupPlacement Nat Resource Resource Resource Nat) := do
  let observation ← inspectDirectory execution key
  pure (placementModel observation)
private def contentView (execution : ActualRun) (key : ObservationKey) :
    Except Failure (BackupContentAccess Nat Resource Resource Resource Nat) := do
  let observation ← inspectDirectory execution key
  checkContentFailures observation
  pure (contentModel observation)

def observeLiteral (execution : ActualRun) (key : ObservationKey) (history : List Diagnostic) :
    Except Failure (BackupPlacement Nat Resource Resource Resource Nat) × List Diagnostic :=
  recordInspection .literal key (literalView execution key) history

def observeContents (execution : ActualRun) (key : ObservationKey) (history : List Diagnostic) :
    Except Failure (BackupContentAccess Nat Resource Resource Resource Nat) × List Diagnostic :=
  recordInspection .contents key (contentView execution key) history

end CWE.BackupFileRuntime
