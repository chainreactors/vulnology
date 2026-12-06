import VulnologyExamples.ComparisonExamples

namespace VulnologyTests.Proofs.ComparisonExamples

theorem comparison_all_missing_factors : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonWithMissingFactors (model missingTenant request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_all

theorem comparison_all_wrong_factors : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonUsingWrongFactors (model wrongDisplay request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_all

theorem comparison_missing_relevant_697 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, request.securityRelevant = true → IncorrectComparison (model missingTenant request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_relevant_697

theorem comparison_wrong_relevant_697 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, request.securityRelevant = true → IncorrectComparison (model wrongDisplay request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_relevant_697

theorem comparison_coincidental_correct_result : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonWithMissingFactors (model missingTenant same) () ∧ (run missingTenant same).verdict = true ∧ IdentityEqual same.left same.right
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_even_when_result_correct

theorem comparison_cross_tenant_acceptance : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in (run missingTenant crossTenant).verdict = true ∧ ¬ IdentityEqual crossTenant.left crossTenant.right
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in cross_tenant_incorrect_acceptance

theorem comparison_wrong_factor_acceptance : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in (run wrongDisplay sameDisplay).verdict = true ∧ ¬ IdentityEqual sameDisplay.left sameDisplay.right
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_display_incorrect_acceptance

theorem comparison_wrong_factor_rejection : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in (run wrongDisplay sameIdentity).verdict = false ∧ IdentityEqual sameIdentity.left sameIdentity.right
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_display_incorrect_rejection

theorem comparison_sibling_overlap : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonWithMissingFactors (model wrongDisplay request) () ∧ ComparisonUsingWrongFactors (model wrongDisplay request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_and_missing_coexist

theorem comparison_security_relevance_required : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ operation request, request.securityRelevant = false → ¬ IncorrectComparison (model operation request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in nonsecurity_not_697

theorem comparison_nonsecurity_still_1023 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonWithMissingFactors (model missingTenant { same with securityRelevant := false }) () ∧ ¬ IncorrectComparison (model missingTenant { same with securityRelevant := false }).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in nonsecurity_still_missing

theorem comparison_optional_permitted_factor : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonUsingWrongFactors (model withOptionalFactor request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in optional_factor_not_wrong

theorem comparison_single_factor_outside_1023 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors { model missingTenant request with required := fun _ factor => factor = .identifier } ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in single_required_not_1023

theorem comparison_absent_execution_not_1023 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors { model missingTenant request with comparison := { (model missingTenant request).comparison with result := fun _ => none } } ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in no_execution_not_1023

theorem comparison_absent_execution_not_1025 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonUsingWrongFactors { model wrongDisplay request with comparison := { (model wrongDisplay request).comparison with result := fun _ => none } } ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in no_execution_not_1025

theorem comparison_incorrect_single_verdict : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, request.securityRelevant = true → IncorrectComparison (model invertResult request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in inverted_is_incorrect

theorem comparison_repaired_complete_contract : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, Correct request (evaluate repaired.expression request)
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_correct

theorem comparison_repaired_not_697 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ IncorrectComparison (model repaired request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_no_697

theorem comparison_repaired_not_1023 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors (model repaired request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_no_1023

theorem comparison_repaired_not_1025 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonUsingWrongFactors (model repaired request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_no_1025

theorem comparison_missing_left_audited : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ operation history, execute operation ⟨7, none, some same.right, true⟩ history = (.error .missingLeft, history ++ [⟨7, .error .missingLeft⟩])
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_left_audited

theorem comparison_missing_right_audited : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ operation history, execute operation ⟨7, some same.left, none, true⟩ history = (.error .missingRight, history ++ [⟨7, .error .missingRight⟩])
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_right_audited

theorem comparison_exact_audit : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ operation input history, (execute operation input history).2 = history ++ [⟨input.occurrence, auditOutcome (execute operation input history).1⟩]
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in execute_preserves_audit

theorem comparison_valid_equality_available : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in (run repaired sameIdentity).verdict = true
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in by rfl

theorem comparison_unequal_entities_rejected : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in (run repaired crossTenant).verdict = false
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in by rfl

theorem comparison_report_erasure_not_697 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ IncorrectComparison (model eraseReport request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in erased_report_no_697

theorem comparison_report_erasure_not_1023 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors (model eraseReport request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in erased_report_no_1023

theorem comparison_erased_report_still_compares : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, (run eraseReport request).observations = [] ∧ Examined (evaluate eraseReport.expression request) .tenant ∧ Examined (evaluate eraseReport.expression request) .identifier
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in erased_report_still_compares

theorem comparison_erased_report_fails_complete_refinement : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, run eraseReport request ≠ run repaired request
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in erased_report_fails_complete_refinement

theorem comparison_unrelated_display_report_not_wrong : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, CWE.ComparisonProtocol.read request .display ∈ (run unrelatedDisplayReport request).observations ∧ ¬ ComparisonUsingWrongFactors (model unrelatedDisplayReport request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in unused_display_report_not_wrong

theorem comparison_constant_no_actual_comparison : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ∃ evaluated, (model constantWithReadReport request).comparison.Performed () evaluated
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in constant_has_no_actual_comparison

theorem comparison_constant_report_not_697 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ IncorrectComparison (model constantWithReadReport request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in constant_report_no_697

theorem comparison_constant_report_not_1023 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors (model constantWithReadReport request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in constant_report_no_1023

theorem comparison_constant_report_not_1025 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonUsingWrongFactors (model constantWithReadReport request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in constant_report_no_1025

theorem comparison_report_reads_not_actual_factors : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, (run constantWithReadReport request).observations ≠ [] ∧ ∀ factor, ¬ Examined (evaluate constantWithReadReport.expression request) factor
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in reads_do_not_create_actual_factors

theorem comparison_alias_complete_contract : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, Correct request (evaluate viaAlias.expression request)
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in alias_correct

theorem comparison_alias_not_missing : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors (model viaAlias request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in alias_no_1023

theorem comparison_report_cannot_hide_wrong_factor : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonUsingWrongFactors (model { wrongDisplay with reporting := .erase } request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in report_cannot_hide_wrong_factor

theorem comparison_report_cannot_supply_missing_factor : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonWithMissingFactors (model { missingTenant with reporting := .appendReads [.tenant] } request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in report_cannot_supply_missing_factor

theorem comparison_actual_inputs_same_entities : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ expression request event, event ∈ (evaluate expression request).actual → event.input = CWE.ComparisonProtocol.read request event.input.factor ∧ event.equal = event.input.equal
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in evaluation_binds_same_entities

theorem comparison_eager_factor_execution : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request selection, ExecutesFactors request selection (checkedFactors request selection)
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in checkedFactors_executes

theorem comparison_eager_factor_trace_complete : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request selection factor, factor ∈ selection → checkFactor request factor ∈ checkedFactors request selection
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in checkedFactors_complete

theorem comparison_empty_selection_still_performed : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ∃ evaluated, (model noFactors request).comparison.Performed () evaluated
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in no_factors_still_performed

theorem comparison_empty_selection_checks_none : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request factor, ¬ Examined (evaluate noFactors.expression request) factor
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in no_factors_checks_none

theorem comparison_empty_selection_misses_all : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonWithMissingFactors (model noFactors request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in no_factors_missing_all

theorem comparison_empty_selection_relevant_697 : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, request.securityRelevant = true → IncorrectComparison (model noFactors request).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in no_factors_relevant_697

theorem comparison_reporting_independent_model : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ program reporting request, model { program with reporting := reporting } request = model program request
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in reporting_does_not_change_model

end VulnologyTests.Proofs.ComparisonExamples
