import VulnologyExamples.ClassComparisonExamples

namespace VulnologyTests.Proofs.ClassComparisonExamples

theorem class_comparison_all_name_comparisons : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ request, ComparisonOfClassesByName (model (.apply .classNames) request ⟨.classNames, primitive .classNames request.left request.right⟩ rfl) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in names_are_486

theorem class_comparison_identity_safe : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ request execution (actual : evaluate (.apply .identity) request = .compared execution), ¬ ComparisonOfClassesByName (model (.apply .identity) request execution actual) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in identity_no_486

theorem class_comparison_same_name_distinct_loader : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in className collision.left = className collision.right ∧ loader collision.left ≠ loader collision.right ∧ primitive .classNames collision.left collision.right = true ∧ collision.left ≠ collision.right
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in same_name_different_loader

theorem class_comparison_coincidental_correctness_still_486 : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ComparisonOfClassesByName (model (.apply .classNames) same ⟨.classNames, true⟩ rfl) () ∧ primitive .classNames same.left same.right = primitive .identity same.left same.right
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in coincidentally_correct_still_486

theorem class_comparison_correct_rejection_still_486 : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ComparisonOfClassesByName (model (.apply .classNames) distinct ⟨.classNames, false⟩ rfl) () ∧ primitive .classNames distinct.left distinct.right = primitive .identity distinct.left distinct.right
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in correct_rejection_still_486

theorem class_comparison_nonsecurity_still_486 : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ComparisonOfClassesByName (model (.apply .classNames) { same with securityRelevant := false } ⟨.classNames, true⟩ rfl) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in nonsecurity_still_486

theorem class_comparison_nonclasses_excluded : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ¬ ComparisonOfClassesByName { model (.apply .classNames) same ⟨.classNames, true⟩ rfl with areClasses := fun _ _ _ => False } ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in nonclass_names_not_486

theorem class_comparison_actual_operator_binding : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ¬ (model (.apply .identity) collision ⟨.identity, false⟩ rfl).operation.Applied () .classNames false
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in actual_operator_cannot_be_forged

theorem class_comparison_erased_report_still_486 : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in (ObjectComparisonRuntime.present .eraseOperator (evaluate (.apply .classNames) collision)).reportedOperator = none ∧ ComparisonOfClassesByName (model (.apply .classNames) collision ⟨.classNames, true⟩ rfl) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in erased_report_still_486

theorem class_comparison_forged_report_not_486 : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in (ObjectComparisonRuntime.present (.forgeOperator .classNames) (evaluate (.apply .identity) collision)).reportedOperator = some .classNames ∧ ¬ ComparisonOfClassesByName (model (.apply .identity) collision ⟨.identity, false⟩ rfl) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in forged_name_report_not_486

theorem class_comparison_actual_pair_binding : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ¬ (model (.apply .identity) collision ⟨.identity, false⟩ rfl).operation.actualApply () .plugin .primary .identity false
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in actual_pair_cannot_be_swapped

theorem class_comparison_constant_has_no_comparison : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ value request execution, evaluate (.constant value) request ≠ .compared execution
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ObjectComparisonRuntime.constant_no_comparison primitive

theorem class_comparison_rejection_has_no_comparison : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ request execution, evaluate .reject request ≠ .compared execution
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ObjectComparisonRuntime.rejected_no_comparison primitive

theorem class_comparison_error_and_history_audit : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation ClassToken Operator) input history, (ObjectComparisonRuntime.execute operation input history).2 = history ++ [⟨input.occurrence, ObjectComparisonRuntime.auditOutcome (ObjectComparisonRuntime.execute operation input history).1⟩]
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ObjectComparisonRuntime.execute_audit

theorem class_comparison_missing_left_logged : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation ClassToken Operator) history, ObjectComparisonRuntime.execute operation ⟨9, none, none, true⟩ history = (⟨.error .missingLeft, none⟩, history ++ [⟨9, .error .missingLeft⟩])
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in fun _ _ => rfl

theorem class_comparison_missing_right_logged : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation ClassToken Operator) history, ObjectComparisonRuntime.execute operation ⟨9, some .primary, none, true⟩ history = (⟨.error .missingRight, none⟩, history ++ [⟨9, .error .missingRight⟩])
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in fun _ _ => rfl

end VulnologyTests.Proofs.ClassComparisonExamples
