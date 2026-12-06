import VulnologyExamples.NumericRangeExamples

namespace VulnologyTests.Proofs.NumericRangeExamples

theorem numeric_range_all_missing_minimum : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ request, request.value ≤ request.range.upper → NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) request
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in maximum_only_missing

theorem numeric_range_below_minimum : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in below_minimum

theorem numeric_range_negative_minimum : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) negative
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in negative_minimum

theorem numeric_range_valid_value_still_missing : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) atMinimum
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in safe_value_still_missing

theorem numeric_range_false_verdict_not_evidence : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model pretendMinimum) below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in fake_verdict_not_verification

theorem numeric_range_repaired_all : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ request, ¬ NumericRangeComparisonWithoutMinimumCheck (model repaired) request
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in repaired_all

theorem numeric_range_minimum_inclusive : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in (repaired atMinimum).accepted = true
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in lower_boundary_accepted

theorem numeric_range_maximum_inclusive : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in (repaired atMaximum).accepted = true
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in upper_boundary_accepted

theorem numeric_range_below_rejected : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in (repaired below).accepted = false
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in below_rejected

theorem numeric_range_above_short_circuit : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in repaired above = ⟨some false, none, false⟩
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in above_short_circuit

theorem numeric_range_short_circuit_not_missing : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ¬ NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) above
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in short_circuit_not_missing

theorem numeric_range_ignoring_correct_check_not_839 : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ¬ NumericRangeComparisonWithoutMinimumCheck (model ignoreMinimum) below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ignored_correct_rejection_not_missing

theorem numeric_range_ignoring_correct_check_still_unsafe : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in (ignoreMinimum below).accepted = true ∧ ¬ below.range.Contains below.value
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ignored_rejection_still_unsafe

theorem numeric_range_not_required : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ¬ NumericRangeComparisonWithoutMinimumCheck { model maximumOnly with site := { (model maximumOnly).site with mustValidate := fun _ => False } } below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in not_required_not_missing

theorem numeric_range_out_of_scope : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ¬ NumericRangeComparisonWithoutMinimumCheck { model maximumOnly with site := { (model maximumOnly).site with inScope := fun _ => False } } below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in out_of_scope_not_missing

theorem numeric_range_not_received : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ¬ NumericRangeComparisonWithoutMinimumCheck { model maximumOnly with site := { (model maximumOnly).site with received := fun _ => False } } below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in not_received_not_missing

theorem numeric_range_type_invariant : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ maximum value, ¬ NumericRangeComparisonWithoutMinimumCheck (naturalModel maximum) value
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in lower_type_invariant_suffices

theorem numeric_range_invalid_bounds_audited : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ history, execute repaired ⟨7, 5, 1, 3⟩ history = (.error (.reversedBounds 5 1), history ++ [⟨⟨7, 5, 1, 3⟩, .error (.reversedBounds 5 1)⟩])
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in invalid_bounds_audited

theorem numeric_range_all_valid_admission : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ request, (repaired request).accepted = true ↔ request.range.Contains request.value
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in repaired_accepted_iff

theorem numeric_range_all_upper_correct : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ request, (model repaired).upperValidation.Correct request
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in repaired_upper_correct

theorem numeric_range_exact_audit : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ check input history, (execute check input history).2 = history ++ [⟨input, (execute check input history).1⟩]
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in execute_preserves_audit

theorem numeric_range_all_reversed_bounds : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ check input history, input.maximum < input.minimum → execute check input history = (.error (.reversedBounds input.minimum input.maximum), history ++ [⟨input, .error (.reversedBounds input.minimum input.maximum)⟩])
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in execute_rejects_reversed

theorem numeric_range_absent_or_false_acceptance : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ (m : NumericRangeValidation Request) request, NumericRangeComparisonWithoutMinimumCheck m request ↔ m.lowerValidation.Applies request ∧ m.MaximumVerified request ∧ (m.lowerCheck request = none ∨ (m.lowerCheck request = some true ∧ ¬ (m.range request).lower ≤ m.value request))
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in missingMinimum_iff_absent_or_falseAcceptance

end VulnologyTests.Proofs.NumericRangeExamples
