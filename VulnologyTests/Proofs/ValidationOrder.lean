import Vulnology.Mod.ValidationOrder

namespace VulnologyTests.Proofs.ValidationOrder

theorem order_filter_invalidates : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeFilter markerFilter filterSequence "adXmin".toList
) :=
CWE.ValidationOrderExamples.filtering_invalidates_precheck

theorem order_filter_collapse : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in UnsafeDataCollapse markerFilter "adXmin".toList
) :=
CWE.ValidationOrderExamples.filtered_value_collapses

theorem order_filter_unchanged_safe : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ¬ ValidateBeforeFilter markerFilter filterSequence "guest".toList
) :=
CWE.ValidationOrderExamples.unchanged_safe_value_is_not_order_defect

theorem order_filter_rejected : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ¬ ValidateBeforeFilter markerFilter filterSequence "admin".toList
) :=
CWE.ValidationOrderExamples.rejected_input_is_not_missed_by_filter

theorem order_filter_rechecked : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, ¬ ValidateBeforeFilter markerFilter recheckedFilter input
) :=
CWE.ValidationOrderExamples.effective_output_recheck_excludes_filter_order_defect

theorem order_canonical_alias : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeCanonicalize aliasCanonicalization canonicalSequence "ADMIN".toList
) :=
CWE.ValidationOrderExamples.alias_bypasses_early_validation

theorem order_canonical_forbidden : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ¬ notAdmin (normalize "ADMIN".toList)
) :=
CWE.ValidationOrderExamples.canonical_output_is_forbidden

theorem order_canonical_idempotent : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, normalize (normalize input) = normalize input
) :=
CWE.ValidationOrderExamples.normalize_idempotent

theorem order_canonical_first : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, ¬ ValidateBeforeCanonicalize aliasCanonicalization canonicalFirst input
) :=
CWE.ValidationOrderExamples.canonical_first_excludes_wrong_order

theorem order_filter_first : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, ¬ ValidateBeforeFilter markerFilter filterFirst input
) :=
CWE.ValidationOrderExamples.filter_first_excludes_wrong_order

theorem order_early_format : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, ¬ ValidateBeforeCanonicalize aliasCanonicalization earlyFormatCheck input
) :=
CWE.ValidationOrderExamples.early_format_check_is_not_wrong_order

theorem order_absent_check : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, ¬ ValidateBeforeCanonicalize aliasCanonicalization absentCheck input
) :=
CWE.ValidationOrderExamples.absent_check_is_not_early_validation

theorem order_canonical_rechecked : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ∀ input, ¬ ValidateBeforeCanonicalize aliasCanonicalization effectiveRecheck input
) :=
CWE.ValidationOrderExamples.effective_output_recheck_excludes_canonical_order_defect

theorem case_179_canonical_parent : (
open CWE in ∀ {R V M : Type} {c : Canonicalization R V} {s : ValidationOrder c.transformation M} {r : R} {p : R → V → V → Prop}, ValidateBeforeCanonicalize c s r → p r (c.transformation.input r) (c.transformation.output r) → (∃ x y, p r x y ∧ x ≠ y) → EarlyValidation s p r
) :=
@CWE.canonicalization_with_protection_implies_earlyValidation

theorem case_179_filter_parent : (
open CWE in ∀ {R V M : Type} {f : DataFilter R V} {s : ValidationOrder f.transformation M} {r : R} {p : R → V → V → Prop}, ValidateBeforeFilter f s r → s.requiresTransformFirst r → p r (f.transformation.input r) (f.transformation.output r) → EarlyValidation s p r
) :=
@CWE.filtering_with_protection_implies_earlyValidation

end VulnologyTests.Proofs.ValidationOrder
