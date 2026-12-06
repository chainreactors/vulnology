import VulnologyExamples.TypedComparisonExamples

namespace VulnologyTests.Proofs.TypedComparisonExamples

theorem typed_comparison_all_checked_safe : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ request execution (actual : run .checked request = .compared execution), ¬ ComparisonOfIncompatibleTypes (model .checked request execution actual) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in checked_no_1024

theorem typed_comparison_all_normalized_safe : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ request execution (actual : run .normalizeIntegers request = .compared execution), ¬ ComparisonOfIncompatibleTypes (model .normalizeIntegers request execution actual) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in normalized_no_1024

theorem typed_comparison_all_compatible_available : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ request, Compatible request.left.typeOf request.right.typeOf → run .checked request = .compared (primitive request.left request.right)
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in checked_has_result

theorem typed_comparison_all_checked_exact_operands : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ request execution, run .checked request = .compared execution → execution = primitive request.left request.right
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in @checked_result

theorem typed_comparison_actual_incompatible : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ComparisonOfIncompatibleTypes (model .direct textInteger (primitive textInteger.left textInteger.right) rfl) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in actual_text_integer

theorem typed_comparison_nonsecurity_incompatible : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ComparisonOfIncompatibleTypes (model .direct { textInteger with securityRelevant := false } (primitive textInteger.left textInteger.right) rfl) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in nonsecurity_still_1024

theorem typed_comparison_different_compatible_types_safe : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ¬ ComparisonOfIncompatibleTypes (model .direct crossNumeric (primitive crossNumeric.left crossNumeric.right) rfl) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in cross_numeric_safe

theorem typed_comparison_same_text_type_safe : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ¬ ComparisonOfIncompatibleTypes (model .direct sameText (primitive sameText.left sameText.right) rfl) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in same_text_safe

theorem typed_comparison_text_number_is_unreliable : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .direct textInteger = .compared ⟨.text "42", .integer 42, .unreliable⟩
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

theorem typed_comparison_guard_prevents_comparison : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .checked textInteger = .error .incompatibleTypes
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by decide

theorem typed_comparison_explicit_normalization : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .normalizeIntegers textInteger = .compared (primitive (.integer 42) (.integer 42))
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in normalization_changes_actual_operands

theorem typed_comparison_integer_natural_equal : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .checked crossNumeric = .compared ⟨.natural 42, .integer 42, .value true⟩
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by decide

theorem typed_comparison_negative_not_natural : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in CWE.TypedComparisonProtocol.compare (.integer (-1)) (.natural 1) = .value false
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

theorem typed_comparison_same_text_is_not_parsed : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in CWE.TypedComparisonProtocol.compare (.text "042") (.text "42") = .value false
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by decide

theorem typed_comparison_boolean_not_integer : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .direct booleanInteger = .compared ⟨.boolean true, .integer 1, .unreliable⟩
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

theorem typed_comparison_bad_left_parse_error : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .normalizeIntegers badText = .error .invalidLeftInteger
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by decide

theorem typed_comparison_bad_right_parse_error : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .normalizeIntegers { textInteger with right := .text "?" } = .error .invalidRightInteger
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by decide

theorem typed_comparison_unsupported_left_conversion : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .normalizeIntegers booleanInteger = .error .unsupportedLeftConversion
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

theorem typed_comparison_unsupported_right_conversion : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .normalizeIntegers { textInteger with right := .boolean true } = .error .unsupportedRightConversion
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by decide

theorem typed_comparison_constant_is_not_comparison : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ value request execution, run (.constant value) request ≠ .compared execution
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in constant_no_comparison

theorem typed_comparison_rejected_is_not_comparison : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ request execution, run .rejectAll request ≠ .compared execution
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in rejectAll_no_comparison

theorem typed_comparison_missing_left_audited : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ operation history, execute operation ⟨29, none, some (.integer 42), true⟩ history = (.error .missingLeft, history ++ [⟨29, .rejected .missingLeft⟩])
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in unknown_left_is_audited

theorem typed_comparison_missing_right_audited : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ operation history, execute operation ⟨30, some (.text "42"), none, true⟩ history = (.error .missingRight, history ++ [⟨30, .rejected .missingRight⟩])
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in unknown_right_is_audited

theorem typed_comparison_all_audit_preserved : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ operation input history, (execute operation input history).2 = history ++ [⟨input.occurrence, auditOutcome (execute operation input history).1⟩]
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in execute_audit

theorem typed_comparison_incompatible_audit_retained : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ history, execute (run .checked) ⟨17, some (.text "42"), some (.integer 42), true⟩ history = (.error .incompatibleTypes, history ++ [⟨17, .rejected .incompatibleTypes⟩])
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by intro history; rfl

theorem typed_comparison_parse_error_audited : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ history, execute (run .normalizeIntegers) ⟨20, some (.text "unknown"), some (.integer 42), true⟩ history = (.error .invalidLeftInteger, history ++ [⟨20, .rejected .invalidLeftInteger⟩])
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by intro history; rfl

theorem typed_comparison_unreliable_is_audited : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ∀ history, (execute (run .direct) ⟨17, some (.text "42"), some (.integer 42), true⟩ history).2 = history ++ [⟨17, .unreliable⟩]
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by intro history; rfl

theorem typed_comparison_checked_availability : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in Supported .checked
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in checked_supported

end VulnologyTests.Proofs.TypedComparisonExamples
