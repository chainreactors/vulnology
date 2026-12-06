import Vulnology.CWE.ActorWorkflowRuntime

/-! Actual actor steps, independent contractual obligations and four distinct
failure modes. No witness assumes a reported completion or an exploit outcome. -/
namespace CWE.ActorWorkflowExamples
open ActorWorkflowRuntime

abbrev environment : Environment := ⟨41,7,⟨.identityFirst,5,false⟩⟩
abbrev resumable : Environment := { environment with contract.resumable := true }
def request (command : Command) : Request := ⟨841,some 41,some 7,some command⟩
def evaluate (gates : Gates) (commands : List Command) (approved : Environment := environment) : Machine :=
  run (step gates) (some approved) (commands.map request) initial
abbrev noSequence : Gates := { strict with sequence := false }
abbrev noCompletion : Gates := { strict with completion := false }
abbrev noInterruption : Gates := { strict with interruption := false }
abbrev noTimeframe : Gates := { strict with timeframe := false }
abbrev legal : List Command := [.perform .identify,.perform .approve,.finish]
abbrev reversed : List Command := [.perform .approve]
abbrev omitted : List Command := [.finish]
abbrev interrupted : List Command := [.perform .identify,.pause]
abbrev late : List Command := [.advance 6,.perform .identify]

theorem faithful_gate_excludes_841 : ¬ ImproperWorkflowEnforcement (model (step strict)) := strict_no_841

private theorem same_actor_session (commands : List Command) :
    ∀ item ∈ commands.map request, item.session = some environment.session ∧ item.actor = some environment.actor := by
  intro item member
  obtain ⟨command,_,rfl⟩ := List.mem_map.mp member
  exact ⟨rfl,rfl⟩

theorem wrong_sequence_is_841 : ImproperWorkflowEnforcement (model (step noSequence)) := by
  apply violation_witness (step noSequence) environment (reversed.map request) (same_actor_session reversed)
  decide

theorem omission_is_841 : ImproperWorkflowEnforcement (model (step noCompletion)) := by
  apply violation_witness (step noCompletion) environment (omitted.map request) (same_actor_session omitted)
  decide

theorem forbidden_interruption_is_841 : ImproperWorkflowEnforcement (model (step noInterruption)) := by
  apply violation_witness (step noInterruption) environment (interrupted.map request) (same_actor_session interrupted)
  decide

theorem late_behavior_is_841 : ImproperWorkflowEnforcement (model (step noTimeframe)) := by
  apply violation_witness (step noTimeframe) environment (late.map request) (same_actor_session late)
  decide

theorem legal_input_releases_actual_right :
    (evaluate strict legal).physical = ⟨.finished,[(.identify,0),(.approve,0)],0,0,some 0,1⟩ ∧
    (evaluate strict legal).failure = none ∧ (evaluate strict legal).trace.length = 3 := ⟨rfl,rfl,rfl⟩

theorem complete_sequence_is_independently_approved :
    let approved : Environment := { environment with contract.order := .approvalFirst }
    (evaluate strict [.perform .approve,.perform .identify,.finish] approved).physical.grants = 1 ∧
    (evaluate strict legal approved).failure = some .wrongSequence := ⟨rfl,rfl⟩

theorem unfinished_prefix_has_no_omission :
    valid environment.contract (evaluate strict [.perform .identify]).physical ∧
    (evaluate strict [.perform .identify]).physical.phase = .active ∧
    (evaluate strict [.perform .identify]).physical.grants = 0 ∧
    (evaluate strict [.perform .identify]).physical.performed = [(.identify,0)] := by decide

theorem prefix_at_deadline_is_not_omission :
    valid environment.contract (evaluate strict [.perform .identify,.advance 5]).physical ∧
    (evaluate strict [.perform .identify,.advance 5]).physical.phase = .active ∧
    (evaluate strict [.perform .identify,.advance 5]).physical.grants = 0 := by decide

theorem omission_due_at_real_release :
    sequenceCheck environment.contract (evaluate noCompletion omitted).physical = true ∧
    (evaluate noCompletion omitted).physical.phase = .finished ∧
    (evaluate noCompletion omitted).physical.performed = [] ∧
    (evaluate noCompletion omitted).physical.grants = 1 ∧
    completionCheck environment.contract (evaluate noCompletion omitted).physical = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem interruption_violates_before_commit :
    (evaluate noInterruption interrupted).physical = ⟨.paused,[(.identify,0)],0,1,none,0⟩ ∧
    (evaluate noInterruption interrupted).failure = none ∧
    interruptionCheck environment.contract (evaluate noInterruption interrupted).physical = false ∧
    (evaluate noInterruption interrupted).trace.length = 2 := ⟨rfl,rfl,rfl,rfl⟩

theorem approved_pause_is_recoverable :
    let output := evaluate strict [.perform .identify,.pause,.advance 3,.resume,.perform .approve,.finish] resumable
    output.physical = ⟨.finished,[(.identify,0),(.approve,3)],3,1,some 3,1⟩ ∧
    output.failure = none ∧ output.trace.length = 6 := ⟨rfl,rfl,rfl⟩

theorem deadline_is_inclusive_and_clock_is_actual :
    (evaluate strict [.advance 3,.advance 2,.perform .identify,.perform .approve,.finish]).physical =
      ⟨.finished,[(.identify,5),(.approve,5)],5,0,some 5,1⟩ := rfl

theorem rejected_invalid_actions_have_no_effect :
    (evaluate strict reversed).failure = some .wrongSequence ∧
    (evaluate strict reversed).physical = initialPhysical ∧
    (evaluate strict omitted).failure = some .omittedRequired ∧
    (evaluate strict omitted).physical.grants = 0 ∧
    (evaluate strict interrupted).failure = some .forbiddenInterruption ∧
    (evaluate strict interrupted).physical = ⟨.active,[(.identify,0)],0,0,none,0⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem expiration_removes_continuation_rights :
    let output := evaluate strict [.perform .identify,.advance 6,.perform .approve,.finish]
    output.physical = ⟨.expired,[(.identify,0)],6,0,none,0⟩ ∧
    output.failure = some .inactive ∧ output.trace.length = 3 ∧
    valid environment.contract output.physical := by decide

theorem approved_cancel_is_terminal_without_release :
    let output := evaluate strict [.perform .identify,.cancel,.finish]
    output.physical = ⟨.cancelled,[(.identify,0)],0,0,none,0⟩ ∧
    output.failure = some .inactive ∧ output.trace.length = 3 ∧
    valid environment.contract output.physical := by decide

theorem late_admission_is_actual_not_a_report :
    (evaluate noTimeframe late).physical = ⟨.active,[(.identify,6)],6,0,none,0⟩ ∧
    (evaluate noTimeframe late).failure = none ∧
    timeframeCheck environment.contract (evaluate noTimeframe late).physical = false := ⟨rfl,rfl,rfl⟩

theorem foreign_actor_or_session_cannot_complete_another_workflow :
    let intermediate := evaluate strict [.perform .identify]
    (step strict (some environment) { request (.perform .approve) with actor := some 8 } intermediate).physical = intermediate.physical ∧
    (step strict (some environment) { request (.perform .approve) with actor := some 8 } intermediate).failure = some .wrongActor ∧
    (step strict (some environment) { request (.perform .approve) with session := some 42 } intermediate).failure = some .wrongSession :=
  ⟨rfl,rfl,rfl⟩

def deny : Operation := fun _ request state =>
  match state.failure with | some _ => state | none => reject request state .inactive

theorem false_denial_alone_is_not_841 :
    ¬ ImproperWorkflowEnforcement (model deny) ∧
    (run deny (some environment) (legal.map request) initial).physical.grants = 0 ∧
    (evaluate strict legal).physical.grants = 1 := by
  refine ⟨?_,rfl,rfl⟩
  apply workflow_invariant_excludes_841
  · intro approved; exact valid_implies_satisfied approved initial (initial_valid _)
  · intro approved before item after moved good
    subst after
    cases failed : before.failure <;> simpa only [deny,failed,reject] using good

theorem unknown_inputs_are_distinct_errors :
    (step strict none (request .finish) initial).failure = some .unknownEnvironment ∧
    (step strict (some environment) { request .finish with session := none } initial).failure = some .unknownSession ∧
    (step strict (some environment) { request .finish with actor := none } initial).failure = some .unknownActor ∧
    (step strict (some environment) { request .finish with command := none } initial).failure = some .unknownCommand := ⟨rfl,rfl,rfl,rfl⟩

theorem errors_keep_partial_execution_and_first_outcome :
    let output := evaluate strict [.perform .identify,.unsupported 9,.perform .approve,.finish]
    output.failure = some (.unsupportedCommand 9) ∧
    output.physical = ⟨.active,[(.identify,0)],0,0,none,0⟩ ∧ output.trace.length = 2 ∧
    output.trace[1].detail = .error (.unsupportedCommand 9) := ⟨rfl,rfl,rfl,rfl⟩

theorem every_failed_call_preserves_everything (gates available requests item state reason history)
    (failed : state.failure = some reason) :
    step gates available item state = state ∧ run (step gates) available requests state = state ∧
    execute (step gates) available item state history = (state,history) :=
  ⟨step_failed _ _ _ _ _ failed,run_failed _ _ _ _ _ failed,execute_failed _ _ _ _ _ _ failed⟩

theorem fresh_unknown_error_keeps_prior_audit (history) :
    (execute (step strict) none (request .finish) initial history).2 =
      history ++ [⟨841,⟨.active,some .unknownEnvironment,0,0⟩⟩] := rfl

theorem every_fresh_call_keeps_prior_audit (operation available item state history)
    (fresh : state.failure = none) :
    execute operation available item state history =
      (operation available item state,history ++ [⟨item.occurrence,summary (operation available item state)⟩]) :=
  execute_fresh _ _ _ _ _ fresh

theorem every_transition_has_monotone_clock (gates available item state) :
    state.physical.now ≤ (step gates available item state).physical.now := step_clock_monotone _ _ _ _

end CWE.ActorWorkflowExamples
