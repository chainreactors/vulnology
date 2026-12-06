import Vulnology.Mod.TemporaryPermissionsAdmission

/-! Equations exposing one original program iteration. These compose checked
full-state command equations without adding another execution loop. -/
namespace CWE.TemporaryFileExecution

private instance commandOutcomeEq : DecidableEq (Except Failure Unit)
  | .ok (), .ok () => isTrue rfl
  | .error left, .error right =>
      if same : left = right then isTrue (same ▸ rfl)
      else isFalse (fun impossible => same (Except.error.inj impossible))
  | .ok (), .error _ => isFalse (by intro impossible; cases impossible)
  | .error _, .ok () => isFalse (by intro impossible; cases impossible)

def canonicalCommand : EvaluationMode → Command → Action Unit
  | .observe => command
  | .requireIntendedTemporaryAuthority => admittedCommand

def commandPhase (dispatch : Command → Action Unit) (next : Command) : Action Unit := do
  let _ ← emit (.attempt next.kind)
  dispatch next
  modify fun state => {state with commandIndex := state.commandIndex + 1}

theorem canonical_evaluation_uses_only_the_closed_mode_dispatch
    (mode : EvaluationMode) (request : Request) :
    canonicalEvaluate mode request = evaluateUsing (canonicalCommand mode) request := by
  cases mode <;> rfl

theorem program_using_nil (dispatch : Command → Action Unit) (before : State) :
    StateT.run (ExceptT.run (programUsing dispatch [])) before = (.ok (), before) := by
  rfl

theorem program_using_cons (dispatch : Command → Action Unit) (next : Command)
    (rest : List Command) :
    programUsing dispatch (next :: rest) =
      (commandPhase dispatch next >>= fun _ => programUsing dispatch rest) := by
  simp only [programUsing, commandPhase, List.forIn_cons, map_eq_pure_bind, bind_assoc, pure_bind]

theorem program_using_cons_success (dispatch : Command → Action Unit) (next : Command)
    (rest : List Command) (before after : State)
    (success : StateT.run (ExceptT.run (commandPhase dispatch next)) before = (.ok (), after)) :
    StateT.run (ExceptT.run (programUsing dispatch (next :: rest))) before =
      StateT.run (ExceptT.run (programUsing dispatch rest)) after := by
  rw [program_using_cons, run_bind, success]

theorem program_using_cons_failure (dispatch : Command → Action Unit) (next : Command)
    (rest : List Command) (before after : State) (reason : Failure)
    (failure : StateT.run (ExceptT.run (commandPhase dispatch next)) before = (.error reason, after)) :
    StateT.run (ExceptT.run (programUsing dispatch (next :: rest))) before = (.error reason, after) := by
  rw [program_using_cons, run_bind, failure]

theorem canonical_evaluate_from_complete_execution
    (mode : EvaluationMode) (request : Request) (store : FileInformationRuntime.Store)
    (environment : Environment) (actor : Nat) (outcome : Except Failure Unit) (after : State)
    (knownStore : request.store = some store) (knownEnvironment : request.environment = some environment)
    (knownActor : request.actor = some actor)
    (execution : StateT.run (ExceptT.run (programUsing (canonicalCommand mode) request.commands))
      (initial store environment actor request.creator request.observer) = (outcome, after)) :
    canonicalEvaluate mode request = match outcome with
      | .ok () => .ran after .done
      | .error reason => .ran (finish after reason) (.error reason) := by
  rw [canonical_evaluation_uses_only_the_closed_mode_dispatch]
  simp only [evaluateUsing, knownStore, knownEnvironment, knownActor, execution]
  cases outcome <;> rfl

end CWE.TemporaryFileExecution
