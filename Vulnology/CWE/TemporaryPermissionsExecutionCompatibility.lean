import Vulnology.CWE.TemporaryPermissionsSourceInterpretation
import Vulnology.CWE.TemporaryPermissionsExecutionAudit

/-! Validation-only equations copied from the immutable af3f40094 evaluator.
The production implementation has one shared sequencer/evaluation body. These
reference equations establish full-input compatibility, including rejection,
partial effects, frames, first errors and suffix termination. -/
namespace CWE.TemporaryFileExecution.Compatibility

private def frozenProgram (commands : List Command) : Action Unit := do
  for next in commands do
    let _ ← emit (.attempt next.kind)
    command next
    modify fun state => {state with commandIndex := state.commandIndex + 1}


private def frozenEvaluate (request : Request) : Result :=
  match request.store, request.environment, request.actor with
  | none, _, _ => .rejected request .unknownStore
  | some _, none, _ => .rejected request .unknownEnvironment
  | some _, some _, none => .rejected request .unknownActor
  | some store, some environment, some actor =>
      let started := initial store environment actor request.creator request.observer
      let (outcome, state) := StateT.run (ExceptT.run (frozenProgram request.commands)) started
      match outcome with
      | .ok () => .ran state .done
      | .error reason => .ran (finish state reason) (.error reason)


theorem original_dispatch_is_the_exact_frozen_program
    (commands : List Command) :
    programUsing command commands = frozenProgram commands := by
  rfl

theorem observe_evaluation_is_the_exact_frozen_result_for_every_request
    (request : Request) : evaluate request = frozenEvaluate request := by
  rfl

theorem existing_actual_run_seal_still_binds_the_exact_frozen_evaluator
    (run : ActualRun) : frozenEvaluate run.request = run.result := by
  rw [← observe_evaluation_is_the_exact_frozen_result_for_every_request]
  exact run.actual

theorem original_execution_and_arbitrary_prior_audit_are_exactly_unchanged
    (request : Request) (history : List Audit) :
    execute evaluate request history = execute frozenEvaluate request history := by
  have same : evaluate = frozenEvaluate :=
    funext observe_evaluation_is_the_exact_frozen_result_for_every_request
  rw [same]

theorem parameterized_evaluation_retains_its_first_error_and_latest_committed_state
    (dispatch : Command → Action Unit) (request : Request)
    (store : FileInformationRuntime.Store) (environment : Environment)
    (actor : Nat) (reason : Failure) (committed : State)
    (knownStore : request.store = some store) (knownEnvironment : request.environment = some environment)
    (knownActor : request.actor = some actor)
    (failed : StateT.run (ExceptT.run (programUsing dispatch request.commands))
      (initial store environment actor request.creator request.observer) = (.error reason, committed)) :
    evaluateUsing dispatch request = .ran (finish committed reason) (.error reason) := by
  simp [evaluateUsing, knownStore, knownEnvironment, knownActor, failed]

end CWE.TemporaryFileExecution.Compatibility
