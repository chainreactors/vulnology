import VulnologyExamples.BehaviorOrderExamples

namespace VulnologyTests.Proofs.BehaviorOrderExamples

theorem behavior_order_approved_all_inputs_excludes_696 : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ reporting, ¬IncorrectBehaviorOrder (model ⟨.approved,reporting⟩)
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in approved_order_excludes_696

theorem behavior_order_approved_legal_inputs_available : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ order reporting occurrence before, (evaluate ⟨.approved,reporting⟩ ⟨occurrence,some order,some true,some before⟩).state.cell = some (before+1) ∧ (evaluate ⟨.approved,reporting⟩ ⟨occurrence,some order,some true,some before⟩).state.failure = none ∧ (evaluate ⟨.approved,reporting⟩ ⟨occurrence,some order,some true,some before⟩).state.trace.length = 2
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in approved_valid_input_available

theorem behavior_order_halted_step_retains_everything : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ input behavior state reason, state.failure = some reason → step input behavior state = state
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in halted_step_retains_everything

theorem behavior_order_halted_run_retains_everything : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ input behaviors state reason, state.failure = some reason → run input behaviors state = state
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in halted_run_retains_everything

theorem behavior_order_every_result_retains_history : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ operation request history, execute operation request history = (operation request,history ++ [⟨request.occurrence,summarize (operation request)⟩])
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in every_evaluation_retains_history

theorem behavior_order_unknown_observations_distinct : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ program occurrence before, (evaluate program ⟨occurrence,none,some true,some before⟩).state.failure = some .unknownOrder ∧ (evaluate program ⟨occurrence,some .inspectFirst,none,some before⟩).state.failure = some .unknownInput ∧ (evaluate program ⟨occurrence,some .inspectFirst,some true,none⟩).state.failure = some .unknownCell
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in missing_observations_are_distinct

theorem behavior_order_reports_do_not_change_execution : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ layout reporting request, (evaluate ⟨layout,reporting⟩ request).state = (evaluate ⟨layout,.actual⟩ request).state
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in reporting_preserves_actual_execution

theorem behavior_order_reversed_actual_related_actions : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate reversed request).state = ⟨some 5,[.incremented 4 5,.inspected true],none⟩
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in reversed_has_actual_related_actions

theorem behavior_order_reversed_is_696 : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in IncorrectBehaviorOrder (model reversed)
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in reversed_is_696

theorem behavior_order_equal_results_do_not_repair_order : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate faithful request).state.cell = (evaluate reversed request).state.cell ∧ IncorrectBehaviorOrder (model reversed)
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in same_result_does_not_repair_wrong_order

theorem behavior_order_late_failure_retains_effects : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate reversed rejected).state = ⟨some 5,[.incremented 4 5,.inspected false],some .rejected⟩
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in failed_late_inspection_retains_real_effect

theorem behavior_order_early_rejection_prevents_effect : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate faithful rejected).state = ⟨some 4,[.inspected false],some .rejected⟩
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in faithful_rejection_prevents_later_effect

theorem behavior_order_opposite_approved_order_is_legal : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in conforms faithful { request with order := some .effectFirst } Nat.lt
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in approved_opposite_order_is_not_incorrect

theorem behavior_order_unconstrained_order_is_not_invented : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ∀ program request, request.order = some .either → conforms program request Nat.lt
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in no_order_requirement_does_not_invent_one

theorem behavior_order_unknown_input_retains_partial_state : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate faithful { request with input := none }).state = ⟨some 4,[],some .unknownInput⟩
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in unknown_input_retains_partial_cell

theorem behavior_order_forged_report_does_not_reorder_actions : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate forged request).reported = [.inspect,.effect] ∧ (evaluate forged request).state.trace = [.incremented 4 5,.inspected true]
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in forged_report_cannot_reorder_actual_actions

theorem behavior_order_noop_lacks_availability : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in (evaluate empty request).state.cell = some 4 ∧ (evaluate faithful request).state.cell = some 5
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in empty_program_lacks_legitimate_effect

theorem behavior_order_omission_alone_is_not_wrong_order : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ¬IncorrectBehaviorOrder (model empty)
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in empty_program_is_not_wrong_order

end VulnologyTests.Proofs.BehaviorOrderExamples
