import VulnologyExamples.IterationExamples

namespace VulnologyTests.Proofs.IterationExamples

theorem iteration_674_checked_all_reachable_prefixes_bounded : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ allowance input, ¬ UncontrolledRecursion (recursionModel (.recursion .checked) allowance) input
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in checked_no_674

theorem iteration_674_legal_finite_unchecked_recursion : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ input allowance, input ≤ allowance → ¬ UncontrolledRecursion (recursionModel (.recursion .decreasing) allowance) input
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in legal_finite_recursion_no_674

theorem iteration_674_stationary_actual_allocation_crosses_any_allowance : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ allowance, UncontrolledRecursion (recursionModel (.recursion .stationary) allowance) 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in stationary_recursion_674

theorem iteration_674_finite_overquota_recursion : (
open CWE CWE.IterationRuntime CWE.IterationExamples in UncontrolledRecursion (recursionModel (.recursion .decreasing) 1) 2
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in finite_recursion_674

theorem iteration_674_finite_overquota_actually_returns : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .decreasing) (request 2 1 6) = .ran ⟨⟨.done 2,[]⟩,[.called 2 1 1,.called 1 0 2,.base,.popped 0 1 1,.popped 1 2 0,.returned 2],none⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in finite_recursion_actually_returns

theorem iteration_674_overquota_is_not_infinite_loop : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ¬ LoopWithUnreachableExit (loopModel (.recursion .decreasing) 1) 2
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in recursion_no_835 _ _ _

theorem iteration_674_all_finite_legal_requests_available : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ input allowance budget occurrence, input ≤ allowance → 2*input+2 ≤ budget → ∃ events, evaluate (.recursion .checked) ⟨occurrence,some input,some allowance,some budget⟩ = .ran ⟨⟨.done input,[]⟩,events,none⟩ ∧ events.length = 2*input+2 ∧ TransitionSystem.Runs (Step (.recursion .checked) allowance) (initial (.recursion .checked) input) events ⟨.done input,[]⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in checked_available

theorem iteration_835_decreasing_all_inputs_exclude_infinite_iterations : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ allowance input, ¬ LoopWithUnreachableExit (loopModel (.loop .decreasing) allowance) input
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in decreasing_loop_no_835

theorem iteration_835_stationary_positive_input_has_unreachable_exit : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ allowance input, 0 < input → LoopWithUnreachableExit (loopModel (.loop .stationary) allowance) input
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in stationary_loop_835

theorem iteration_835_stationary_all_finite_prefixes_never_exit : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ allowance input, 0 < input → ∀ events final, TransitionSystem.Runs (Step (.loop .stationary) allowance) (initial (.loop .stationary) input) events final → finished final = none
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in fun _ _ => stationary_loop_never_exits

theorem iteration_835_all_finite_legal_loop_requests_available : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ input allowance budget occurrence, input+1 ≤ budget → ∃ events, evaluate (.loop .decreasing) ⟨occurrence,some input,some allowance,some budget⟩ = .ran ⟨⟨.done input,[]⟩,events,none⟩ ∧ events.length = input+1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in loop_available

theorem iteration_835_recursion_events_are_not_loop_iterations : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ mode allowance input, ¬ LoopWithUnreachableExit (loopModel (.recursion mode) allowance) input
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in recursion_no_835

theorem iteration_835_loop_does_not_allocate_recursion_frames : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ mode allowance input, ¬ UncontrolledRecursion (recursionModel (.loop mode) allowance) input
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in loop_no_674

theorem iteration_835_alternative_path_really_iterates_forever : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∃ states : Nat → Nat, ∃ events : Nat → Bool, states 0 = alternativeExit.initial () ∧ ∀ n, alternativeExit.step () (states n) (events n) (states (n+1)) ∧ alternativeExit.iteration (events n)
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in alternative_endless_path

theorem iteration_835_alternative_exit_prevents_unreachable_exit_claim : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ¬ LoopWithUnreachableExit alternativeExit ()
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in alternative_exit_excludes_835

theorem iteration_835_unscheduled_is_not_infinite_execution : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ¬ LoopWithUnreachableExit unscheduled ()
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in absent_execution_is_not_835

theorem iteration_every_budget_outcome_has_actual_partial_execution : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ program allowance fuel start prior, ∃ events, (drive (step program allowance) fuel start prior).trace = prior ++ events ∧ TransitionSystem.Runs (Step program allowance) start events (drive (step program allowance) fuel start prior).state
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in drive_sound

theorem iteration_checked_error_keeps_first_call : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .checked) (request 2 1 6) = .ran ⟨⟨.descend 1,[()]⟩,[.called 2 1 1],some (.depthLimit 2 1)⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in checked_error_retains_call

theorem iteration_growing_recursion_budget_error_keeps_allocated_stack : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .stationary) (request 1 1 3) = .ran ⟨⟨.descend 1,[(),(),()]⟩,[.called 1 1 1,.called 1 1 2,.called 1 1 3],some .exhausted⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in growing_error_retains_allocations

theorem iteration_stationary_loop_budget_error_is_only_finite_observation : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.loop .stationary) (request 1 1 3) = .ran ⟨⟨.loop 1 3,[]⟩,[.iteration 1 1 1,.iteration 1 1 2,.iteration 1 1 3],some .exhausted⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in stationary_loop_budget_is_not_proof

theorem iteration_finite_loop_can_exhaust_too : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.loop .decreasing) (request 2 1 1) = .ran ⟨⟨.loop 1 1,[]⟩,[.iteration 2 1 1],some .exhausted⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in finite_loop_budget_also_exhausts

theorem iteration_missing_input : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .checked) ⟨73,none,some 2,some 6⟩ = .invalid .missingInput
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in missing_input_explicit

theorem iteration_missing_allowance : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .checked) ⟨73,some 2,none,some 6⟩ = .invalid .missingAllowance
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in missing_allowance_explicit

theorem iteration_missing_budget : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.loop .decreasing) ⟨73,some 2,some 2,none⟩ = .invalid .missingBudget
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in missing_budget_explicit

theorem iteration_denied : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate .deny (request 1 1 4) = .ran ⟨⟨.descend 1,[]⟩,[],some .denied⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in denied_explicit

theorem iteration_unsupported : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate .unsupported (request 1 1 4) = .ran ⟨⟨.descend 1,[]⟩,[],some .unsupported⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in unsupported_explicit

theorem iteration_invalid_state : (
open CWE CWE.IterationRuntime CWE.IterationExamples in step (.recursion .checked) 1 ⟨.loop 1 0,[]⟩ = .error .invalidState
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in invalid_state_explicit

theorem iteration_full_append_only_audit : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩]
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in complete_audit

theorem iteration_error_history_keeps_partial_depth_and_steps : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ history, (execute (fun req => present .actual (evaluate (.recursion .checked) req)) (request 2 1 6) history).2 = history ++ [⟨73,.executed (some (.depthLimit 2 1)) 1 1 none⟩]
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in errors_preserve_history

theorem iteration_forged_report_cannot_erase_actual_error : (
open CWE CWE.IterationRuntime CWE.IterationExamples in present (.forge 2) (evaluate (.recursion .checked) (request 2 1 6)) = ⟨.ran ⟨⟨.descend 1,[()]⟩,[.called 2 1 1],some (.depthLimit 2 1)⟩,some 2⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in forged_report_keeps_actual_error

theorem iteration_674_preexisting_excess_still_recursively_allocates : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ∀ allowance stack, allowance < stack.length → UncontrolledRecursion (resumedRecursionModel (.recursion .stationary) allowance stack) 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in preexisting_excess_recursion_674

theorem iteration_674_ambient_excess_without_recursive_call : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ¬ UncontrolledRecursion ambientExcessLoop 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in ambient_excess_without_recursive_call

theorem iteration_674_zero_allocation_does_not_attribute_ambient_excess : (
open CWE CWE.IterationRuntime CWE.IterationExamples in ¬ UncontrolledRecursion reusedFrame ()
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in zero_allocation_does_not_attribute_ambient_excess

end VulnologyTests.Proofs.IterationExamples
