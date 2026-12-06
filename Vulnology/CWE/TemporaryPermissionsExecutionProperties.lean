import Vulnology.CWE.TemporaryPermissionsScopedExecution
import Vulnology.CWE.FileStoreOperations
import Vulnology.CWE.TemporaryPermissionsExecution

/-! Commit and first-failure laws use the standard transformer directly. They
quantify over arbitrary committed states, errors, continuations and histories. -/
namespace CWE.TemporaryFileExecution

theorem first_failed_action_stops_every_continuation_and_retains_its_state
    (operation : Action Value) (continuation : Value → Action Another)
    (before committed : State) (reason : Failure)
    (failed : StateT.run (ExceptT.run operation) before = (.error reason, committed)) :
    StateT.run (ExceptT.run (operation >>= continuation)) before = (.error reason, committed) := by
  change operation before = (.error reason, committed) at failed
  change StateT.bind operation (ExceptT.bindCont continuation) before = _
  simp only [StateT.bind, failed, ExceptT.bindCont]
  rfl

theorem failure_retains_the_entire_committed_filesystem_and_original_environment
    (committed : State) (reason : Failure) :
    (finish committed reason).files = committed.files ∧
      (finish committed reason).environment = committed.environment ∧
      (finish committed reason).version = committed.version ∧
      (finish committed reason).actor = committed.actor ∧
      (finish committed reason).creator = committed.creator ∧
      (finish committed reason).observer = committed.observer ∧
      (finish committed reason).commandIndex = committed.commandIndex := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem failure_appends_the_original_reason_after_every_committed_frame
    (committed : State) (reason : Failure) :
    (finish committed reason).frames = committed.frames ++
      [⟨committed.frames.length, committed.commandIndex, committed.snapshot, .failed reason⟩] := by
  rfl

theorem recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot
    (committed : State) (effect : Effect) :
    StateT.run (ExceptT.run (emit effect)) committed =
      (.ok committed.frames.length, {committed with frames := committed.frames ++
        [⟨committed.frames.length, committed.commandIndex, committed.snapshot, effect⟩]}) := by
  rfl

theorem rejected_unknown_store_retains_every_original_request_field
    (request : Request) (unknown : request.store = none) :
    evaluate request = .rejected request .unknownStore := by
  simp [evaluate, evaluateUsing, unknown]

theorem admitted_failure_retains_the_first_error_and_exact_latest_committed_state
    (request : Request) (store : FileInformationRuntime.Store) (environment : Environment)
    (actor : Nat) (reason : Failure) (committed : State)
    (knownStore : request.store = some store) (knownEnvironment : request.environment = some environment)
    (knownActor : request.actor = some actor)
    (failed : StateT.run (ExceptT.run (program request.commands))
      (initial store environment actor request.creator request.observer) = (.error reason, committed)) :
    evaluate request = .ran (finish committed reason) (.error reason) := by
  have failedUsing : StateT.run (ExceptT.run (programUsing command request.commands))
      (initial store environment actor request.creator request.observer) = (.error reason, committed) := failed
  simp [evaluate, evaluateUsing, knownStore, knownEnvironment, knownActor, failedUsing]

end CWE.TemporaryFileExecution
