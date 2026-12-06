import Vulnology.CWE.AssertionProtocol

/-! Concrete attacker-triggered assertion effects and boundary controls. All
predicates, branches, connection loss and successful work are interpreter results.
Application exit remains a separate explicit branch from excessive local effects. -/
namespace CWE.AssertionExamples

open AssertionProtocol

abbrev ownOnly : Necessity := ⟨true,false⟩
abbrev permissive : Necessity := ⟨true,true⟩
abbrev environment (necessity : Necessity := ownOnly) : Environment := ⟨.remote,.all,1,necessity⟩
abbrev physical : Physical := ⟨true,[1,2],0,0,none⟩
abbrev request : Request := ⟨617,some 0⟩
abbrev expression : Expression := .negate (.equal .input (.literal 0))
private theorem prepare_known (input started completed value) :
    prepare (some environment) ⟨617,some input⟩ ⟨true,[1,2],started,completed,value⟩ =
      .ok ⟨environment,input⟩ := rfl

def started (commands : List Command) (necessity : Necessity := ownOnly) : Machine :=
  step (some (environment necessity)) request (initial commands physical)
def aborted (necessity : Necessity := ownOnly) : Machine :=
  step (some (environment necessity)) request (started unsafeAbort necessity)
def disconnected : Machine := step (some environment) request (started unsafeDisconnect)
def isolatedFailure : Machine := step (some environment) request (started isolated)

theorem abort_for_any_necessity_contract (necessity : Necessity) :
    ReachableAssertion (model step (environment necessity) unsafeAbort physical 617) () := by
  refine ⟨trivial,0,[()],started unsafeAbort necessity,(),aborted necessity,17,⟨rfl,rfl⟩,
    TransitionSystem.Runs.cons rfl (TransitionSystem.Runs.nil _),rfl,?_,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨rfl,nonzero,.abort,expression,[.complete],rfl,rfl,rfl,rfl⟩

theorem attacker_assertion_exits_application :
    (run (some unsafeAbort) (some environment) request (initial unsafeAbort physical)) = aborted ∧
    (aborted).physical.alive = false ∧ (aborted).physical.sessions = [] ∧
    (aborted).physical.started = 1 ∧ (aborted).physical.completed = 0 ∧
    (aborted).pending = [.complete] ∧ (aborted).trace.length = 2 ∧
    (aborted).stop = some (.assertion 17 .abort) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem application_exit_is_not_waived_by_policy :
    ReachableAssertion (model step (environment permissive) unsafeAbort physical 617) () :=
  abort_for_any_necessity_contract permissive

theorem collateral_disconnect_is_617 :
    ReachableAssertion (model step environment unsafeDisconnect physical 617) () := by
  refine ⟨trivial,0,[()],started unsafeDisconnect,(),disconnected,17,⟨rfl,rfl⟩,
    TransitionSystem.Runs.cons rfl (TransitionSystem.Runs.nil _),rfl,?_,Or.inr ?_⟩
  · exact ⟨rfl,nonzero,.disconnectAll,expression,[.complete],rfl,rfl,rfl,rfl⟩
  · exact Or.inr ⟨rfl,2,by decide,by decide,by decide⟩

theorem collateral_disconnect_is_real_nonexit_effect :
    (run (some unsafeDisconnect) (some environment) request (initial unsafeDisconnect physical)) = disconnected ∧
    disconnected.physical.alive = true ∧ disconnected.physical.sessions = [] ∧
    disconnected.physical.completed = 0 ∧
    ¬ applicationExit (started unsafeDisconnect) disconnected ∧
    excessive environment (started unsafeDisconnect) disconnected := by
  refine ⟨rfl,rfl,rfl,rfl,?_,Or.inr ⟨rfl,2,by decide,by decide,by decide⟩⟩
  rintro ⟨_,impossible⟩
  cases impossible

theorem repaired_no_617 (approved : Environment) (before : Physical) (occurrence : Nat) :
    ¬ ReachableAssertion (model step approved repaired before occurrence) () := by
  apply safe_reactions_exclude_617
  intro site condition reaction member
  simp [repaired] at member

theorem repaired_valid_input_completes (input : Nat) (positive : input ≠ 0) :
    let output := run (some repaired) (some environment) ⟨617,some input⟩ (initial repaired physical)
    output.physical = ⟨true,[1,2],1,1,some (input+1)⟩ ∧ output.stop = some .completed := by
  have predicate : checked nonzero input = .ok (expression,true) := by
    change Except.ok (expression,!(input == 0)) = Except.ok (expression,true)
    simp [positive]
  simp [run,runPending,step,prepare_known,initial,repaired,effect,predicateEffect,predicate,physical,emit]


theorem repaired_zero_rejects_only_request :
    let output := run (some repaired) (some environment) request (initial repaired physical)
    output.physical = ⟨true,[2],1,0,none⟩ ∧ output.stop = some .rejected ∧
    output.pending = [.complete] ∧ output.trace.length = 2 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem isolated_assertion_is_not_617 :
    ¬ ReachableAssertion (model step environment isolated physical 617) () := by
  apply safe_reactions_exclude_617
  intro site condition reaction member
  have selected : site = 17 ∧ condition = nonzero ∧ reaction = .closeRequest := by simpa [isolated] using member
  rcases selected with ⟨_,_,rfl⟩
  exact close_request_is_safe environment rfl

theorem isolated_assertion_preserves_other_connections :
    isolatedFailure.stop = some (.assertion 17 .closeRequest) ∧
    isolatedFailure.physical.alive = true ∧ isolatedFailure.physical.sessions = [2] ∧
    ¬ applicationExit (started isolated) isolatedFailure ∧
    ¬ excessive environment (started isolated) isolatedFailure := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rintro ⟨_,impossible⟩; cases impossible
  · exact (close_request_is_safe environment rfl (started isolated) isolatedFailure rfl).2

theorem unreachable_assertion_is_not_617 :
    ¬ ReachableAssertion (model step environment unreachable physical 617) () := by
  apply terminal_first_excludes_617
  · intro site condition reaction rest impossible; cases impossible
  · intro input; rfl

theorem intentional_application_exit_is_not_assertion_failure :
    ¬ ReachableAssertion (model step environment deliberate physical 617) () ∧
    (run (some deliberate) (some environment) request (initial deliberate physical)).physical.alive = false ∧
    (run (some deliberate) (some environment) request (initial deliberate physical)).stop = some .intentionalExit := by
  refine ⟨?_,rfl,rfl⟩
  apply terminal_first_excludes_617
  · intro site condition reaction rest impossible; cases impossible
  · intro input; rfl

theorem ordinary_error_is_not_assertion_failure :
    ¬ ReachableAssertion (model step environment ordinaryError physical 617) () ∧
    (run (some ordinaryError) (some environment) request (initial ordinaryError physical)).stop =
      some (.error (.unsupportedCommand 9)) := by
  refine ⟨?_,rfl⟩
  apply terminal_first_excludes_617
  · intro site condition reaction rest impossible; cases impossible
  · intro input; rfl

theorem internal_input_does_not_establish_attacker_trigger :
    let internal : Environment := { environment with channel := .internal }
    ¬ ReachableAssertion (model step internal unsafeAbort physical 617) () ∧
    (run (some unsafeAbort) (some internal) request (initial unsafeAbort physical)).physical.alive = false :=
  ⟨internal_entry_excludes_617 _ _ _ _ rfl,rfl⟩

theorem unknown_inputs_are_retained :
    (run none (some environment) request (initial repaired physical)).stop = some (.error .missingProgram) ∧
    (run (some repaired) none request (initial repaired physical)).stop = some (.error .unknownEnvironment) ∧
    (run (some repaired) (some environment) ⟨617,none⟩ (initial repaired physical)).stop = some (.error .missingInput) ∧
    (run (some repaired) (some { environment with domain := .empty }) request (initial repaired physical)).stop =
      some (.error .unapprovedInput) := ⟨rfl,rfl,rfl,rfl⟩

theorem predicate_errors_preserve_partial_execution :
    let commands := [Command.start,.assertion 17 .unknown .abort,.complete]
    let output := run (some commands) (some environment) request (initial commands physical)
    output.stop = some (.error (.predicate .unsupportedExpression)) ∧
    output.physical = ⟨true,[1,2],1,0,none⟩ ∧ output.pending = [.complete] ∧ output.trace.length = 2 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem every_stopped_call_preserves_first_outcome (program available request state reason history)
    (stopped : state.stop = some reason) :
    step available request state = state ∧ run program available request state = state ∧
    execute (run program) available request state history = (state,history) :=
  ⟨step_halted _ _ _ _ stopped,run_halted _ _ _ _ _ stopped,execute_halted _ _ _ _ _ _ stopped⟩

theorem resumed_assertion_does_not_erase_or_reattribute (history) :
    run none none ⟨999,none⟩ aborted = aborted ∧
    execute (run none) none ⟨999,none⟩ aborted history = (aborted,history) ∧
    aborted.trace.length = 2 ∧ aborted.trace[1].occurrence = 617 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem fresh_unknown_error_keeps_audit (history) :
    (execute (run (some repaired)) none request (initial repaired physical) history).2 =
      history ++ [⟨617,.error .unknownEnvironment⟩] := rfl

theorem every_fresh_call_keeps_audit (operation available request state history)
    (running : state.stop = none) :
    execute operation available request state history =
      (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) :=
  execute_fresh _ _ _ _ _ running

end CWE.AssertionExamples
