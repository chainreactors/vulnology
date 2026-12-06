import VulnologyExamples.ObjectComparisonExamples

namespace VulnologyTests.Proofs.ObjectComparisonExamples

theorem object_comparison_contents_safe : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ goal request execution (actual : evaluate (.apply .contents) request = .compared execution), ¬ ComparisonOfReferencesInsteadOfContents (model goal (.apply .contents) request execution actual) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in contents_no_595

theorem object_comparison_actual_equivalent_reference_miss : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ request execution (actual : evaluate (.apply .references) request = .compared execution), contents request.left = contents request.right → request.left ≠ request.right → ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) request execution actual) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in references_miss_595

theorem object_comparison_copies_missed : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) copies ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in copies_missed

theorem object_comparison_interned_detected : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ¬ ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) interned ⟨.references, true⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in interned_detected_not_595

theorem object_comparison_nonequivalent_excluded : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ¬ ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) different ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in nonequivalent_not_595

theorem object_comparison_intended_identity_excluded : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ¬ ComparisonOfReferencesInsteadOfContents (model .identity (.apply .references) copies ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in required_content_is_independent

theorem object_comparison_nonsecurity_still_595 : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) { copies with securityRelevant := false } ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in nonsecurity_still_595

theorem object_comparison_actual_content_and_rejection : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in contents copies.left = contents copies.right ∧ primitive .references copies.left copies.right = false ∧ primitive .contents copies.left copies.right = true
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in actual_reference_rejection

theorem object_comparison_actual_result_binding : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ¬ (model .contents (.apply .references) copies ⟨.references, false⟩ rfl).operation.Applied () .references true
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in wrong_result_cannot_bind

theorem object_comparison_erased_report_still_595 : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in (ObjectComparisonRuntime.present .eraseOperator (evaluate (.apply .references) copies)).reportedOperator = none ∧ ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) copies ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in erased_report_still_595

theorem object_comparison_forged_report_not_595 : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in (ObjectComparisonRuntime.present (.forgeOperator .references) (evaluate (.apply .contents) copies)).reportedOperator = some .references ∧ ¬ ComparisonOfReferencesInsteadOfContents (model .contents (.apply .contents) copies ⟨.contents, true⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in forged_reference_report_not_595

theorem object_comparison_actual_pair_binding : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ¬ (model .contents (.apply .references) copies ⟨.references, false⟩ rfl).operation.actualApply () .duplicate .canonical .references false
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in actual_pair_cannot_be_swapped

theorem object_comparison_constant_has_no_comparison : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ value request execution, evaluate (.constant value) request ≠ .compared execution
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ObjectComparisonRuntime.constant_no_comparison primitive

theorem object_comparison_rejection_has_no_comparison : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ request execution, evaluate .reject request ≠ .compared execution
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ObjectComparisonRuntime.rejected_no_comparison primitive

theorem object_comparison_error_and_history_audit : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation Reference Primitive) input history, (ObjectComparisonRuntime.execute operation input history).2 = history ++ [⟨input.occurrence, ObjectComparisonRuntime.auditOutcome (ObjectComparisonRuntime.execute operation input history).1⟩]
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ObjectComparisonRuntime.execute_audit

theorem object_comparison_missing_left_logged : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation Reference Primitive) history, ObjectComparisonRuntime.execute operation ⟨9, none, none, true⟩ history = (⟨.error .missingLeft, none⟩, history ++ [⟨9, .error .missingLeft⟩])
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in fun _ _ => rfl

theorem object_comparison_missing_right_logged : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∀ (operation : ObjectComparisonRuntime.Operation Reference Primitive) history, ObjectComparisonRuntime.execute operation ⟨9, some .canonical, none, true⟩ history = (⟨.error .missingRight, none⟩, history ++ [⟨9, .error .missingRight⟩])
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in fun _ _ => rfl

end VulnologyTests.Proofs.ObjectComparisonExamples
