import VulnologyExamples.IterationLimitsExamples

namespace VulnologyTests.Proofs.IterationLimitsExamples

theorem iteration_limits_bounded_all_real_prefixes : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ input allowance, ¬ ExcessiveIteration (model true allowance) input
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in bounded_model_has_no_834

theorem iteration_limits_all_actual_budget_outcomes_counted : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ request input allowance execution, request.input = some input → request.allowance = some allowance → evaluate request = .executed (.ran execution) → execution.trace.countP counted ≤ allowance
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in by intro request input allowance execution knownInput knownAllowance actual; exact every_success_has_bounded_actual_iterations knownInput knownAllowance actual

theorem iteration_limits_all_legal_finite_inputs_complete : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ input allowance budget occurrence, input ≤ allowance → input+1 ≤ budget → ∃ events, evaluate ⟨occurrence,some input,some allowance,some budget⟩ = .executed (.ran ⟨⟨.done input,[]⟩,events,none⟩) ∧ events.length = input+1
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in all_legal_inputs_complete

theorem iteration_limits_infinite_loop_crosses_finite_limit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ (execution : LoopExecution Nat Nat Nat) (context : Nat) (counted : Nat → Bool) (allowance : Nat → Nat), (∀ event, counted event = true ↔ execution.iteration event) → LoopWithUnreachableExit execution context → ExcessiveIteration (IterationLimit.ofLoop execution counted allowance) context
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in fun _ _ _ _ aligned bad => unreachableLoop_exceeds_finite_iteration_limit _ _ aligned bad

theorem iteration_limits_finite_excess_returns_and_is_not_infinite : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ExcessiveIteration (model false 1) 2 ∧ unbounded (request 2 1 3) = .executed (.ran completedTwo) ∧ ¬ LoopWithUnreachableExit (loopModel (.loop .decreasing) 1) 2
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ⟨finite_excess,finite_excess_returns,finite_excess_is_not_infinite⟩

theorem iteration_limits_zero_limit_allows_zero_iterations : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate (request 0 0 1) = .executed (.ran ⟨⟨.done 0,[]⟩,[.returned 0],none⟩)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in no_iterations_are_required_at_zero

theorem iteration_limits_exact_limit_is_allowed : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate (request 2 2 3) = .executed (.ran completedTwo)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in exact_limit_is_allowed

theorem iteration_limits_overlimit_input_explicit_rejection : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate (request 2 1 3) = .rejected (.iterationLimit 2 1)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in excessive_input_is_rejected

theorem iteration_limits_exhaustion_retains_partial_trace : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in unbounded (request 2 1 1) = .executed (.ran ⟨⟨.loop 1 1,[]⟩,[.iteration 2 1 1],some .exhausted⟩)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in exhausted_is_partial

theorem iteration_limits_bounded_exhaustion_retains_partial_trace : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate (request 2 2 1) = .executed (.ran ⟨⟨.loop 1 1,[]⟩,[.iteration 2 1 1],some .exhausted⟩)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in bounded_exhaustion_keeps_actual_trace

theorem iteration_limits_fuel_does_not_approve_iterations : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in unbounded (request 2 1 30) = .executed (.ran completedTwo)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in fuel_is_not_iteration_allowance

theorem iteration_limits_returns_and_recursive_calls_are_not_loop_iterations : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ([.returned 7,.called 1 0 1,.base,.popped 0 1 0] : List Event).countP counted = 0
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in noniterations_are_not_counted

theorem iteration_limits_missing_input_explicit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate ⟨89,none,some 1,some 3⟩ = .rejected .missingInput
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in missing_input_is_error

theorem iteration_limits_missing_allowance_explicit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate ⟨89,some 1,none,some 3⟩ = .rejected .missingAllowance
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in missing_allowance_is_error

theorem iteration_limits_missing_budget_explicit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate ⟨89,some 1,some 1,none⟩ = .executed (.invalid .missingBudget)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in missing_budget_is_error

theorem iteration_limits_zero_fuel_distinct_from_unknown : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate (request 1 1 0) = .executed (.ran ⟨⟨.loop 1 0,[]⟩,[],some .exhausted⟩)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in zero_fuel_is_not_unknown

theorem iteration_limits_admission_error_keeps_audit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ history, execute evaluate (request 2 1 3) history = (.rejected (.iterationLimit 2 1),history ++ [⟨89,.rejected (.iterationLimit 2 1)⟩])
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in failed_admission_keeps_prior_audit

theorem iteration_limits_budget_error_keeps_audit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ history, execute evaluate (request 1 1 0) history = (.executed (.ran ⟨⟨.loop 1 0,[]⟩,[],some .exhausted⟩),history ++ [⟨89,.executed (.executed (some .exhausted) 0 0 none)⟩])
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in budget_failure_keeps_prior_audit

theorem iteration_limits_all_results_append_audit : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ∀ operation request history, execute operation request history = (operation request,history ++ [⟨request.occurrence,summary (operation request)⟩])
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in full_audit

end VulnologyTests.Proofs.IterationLimitsExamples
