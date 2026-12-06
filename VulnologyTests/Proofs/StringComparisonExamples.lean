import VulnologyExamples.StringComparisonExamples

namespace VulnologyTests.Proofs.StringComparisonExamples

theorem string_comparison_approved_operators_safe : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ environment operator request execution (actual : evaluate environment (.apply operator) request = .compared execution), approved environment operator = true → ¬ WrongOperatorInStringComparison (model environment (.apply operator) request execution actual) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in approved_no_597

theorem string_comparison_method_safe : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ environment request execution (actual : evaluate environment (.apply .contentMethod) request = .compared execution), ¬ WrongOperatorInStringComparison (model environment (.apply .contentMethod) request execution actual) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in method_no_597

theorem string_comparison_reference_symbol_all_597 : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ request, WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) request ⟨.symbolEq, primitive .referenceSymbol .symbolEq request.left request.right⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in reference_symbol_is_597

theorem string_comparison_conditional_actual_reference_miss : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ request execution (actual : evaluate .referenceSymbol (.apply .symbolEq) request = .compared execution), contents request.left = contents request.right → request.left ≠ request.right → ComparisonOfReferencesInsteadOfContents (objectModel .referenceSymbol (.apply .symbolEq) request execution actual) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in reference_symbol_misses_595

theorem string_comparison_wrong_operator_and_missed_contents : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl) () ∧ ComparisonOfReferencesInsteadOfContents (objectModel .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in wrong_operator_and_missed_contents

theorem string_comparison_interning_does_not_approve : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) () ∧ ¬ ComparisonOfReferencesInsteadOfContents (objectModel .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in interning_does_not_approve_operator

theorem string_comparison_same_spelling_value_semantics_safe : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in spelling .symbolEq = "==" ∧ ¬ WrongOperatorInStringComparison (model .contentSymbol (.apply .symbolEq) copies ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in value_semantics_same_spelling_not_597

theorem string_comparison_fixed_host_semantics : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in primitive .referenceSymbol .symbolEq copies.left copies.right = false ∧ primitive .contentSymbol .symbolEq copies.left copies.right = true
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in profile_is_not_input

theorem string_comparison_wrong_operator_without_reference : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in WrongOperatorInStringComparison (model .contentSymbol (.apply .notEqual) interned ⟨.notEqual, false⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in non_reference_wrong_operator

theorem string_comparison_nonstrings_excluded : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ¬ WrongOperatorInStringComparison { model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl with areStrings := fun _ _ _ => False } ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in nonstrings_not_597

theorem string_comparison_erased_report_still_597 : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in (ObjectComparisonRuntime.present .eraseOperator (evaluate .referenceSymbol (.apply .symbolEq) interned)).reportedOperator = none ∧ WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in erased_report_still_597

theorem string_comparison_forged_method_report_still_597 : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in (ObjectComparisonRuntime.present (.forgeOperator .contentMethod) (evaluate .referenceSymbol (.apply .symbolEq) interned)).reportedOperator = some .contentMethod ∧ WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in forged_method_report_still_597

theorem string_comparison_constant_report_not_execution : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ request, (ObjectComparisonRuntime.present (.forgeOperator .symbolEq) (evaluate .referenceSymbol (.constant true) request)).reportedOperator = some .symbolEq ∧ ∀ execution, evaluate .referenceSymbol (.constant true) request ≠ .compared execution
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in constant_report_cannot_construct_execution

theorem string_comparison_actual_pair_binding : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ¬ (model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl).operation.actualApply () .duplicate .canonical .symbolEq false
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in actual_pair_cannot_be_swapped

theorem string_comparison_constant_has_no_comparison : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ value request execution, evaluate .referenceSymbol (.constant value) request ≠ .compared execution
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ObjectComparisonRuntime.constant_no_comparison (primitive .referenceSymbol)

theorem string_comparison_rejection_has_no_comparison : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ request execution, evaluate .referenceSymbol .reject request ≠ .compared execution
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ObjectComparisonRuntime.rejected_no_comparison (primitive .referenceSymbol)

theorem string_comparison_error_and_history_audit : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation Reference Operator) input history, (ObjectComparisonRuntime.execute operation input history).2 = history ++ [⟨input.occurrence, ObjectComparisonRuntime.auditOutcome (ObjectComparisonRuntime.execute operation input history).1⟩]
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ObjectComparisonRuntime.execute_audit

theorem string_comparison_missing_left_logged : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation Reference Operator) history, ObjectComparisonRuntime.execute operation ⟨9, none, none, true⟩ history = (⟨.error .missingLeft, none⟩, history ++ [⟨9, .error .missingLeft⟩])
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in fun _ _ => rfl

theorem string_comparison_missing_right_logged : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation Reference Operator) history, ObjectComparisonRuntime.execute operation ⟨9, some .canonical, none, true⟩ history = (⟨.error .missingRight, none⟩, history ++ [⟨9, .error .missingRight⟩])
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in fun _ _ => rfl

end VulnologyTests.Proofs.StringComparisonExamples
