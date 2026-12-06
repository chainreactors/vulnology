import VulnologyExamples.IntegerCoercionExamples

namespace VulnologyTests.Proofs.IntegerCoercionExamples

theorem coercion_negative_to_unsigned : (
open CWE CWE.CoercionExamples in SignedToUnsignedError (wrapping signedByte unsignedByte) (-1)
) :=
CWE.CoercionExamples.negative_signed_to_unsigned

theorem coercion_large_to_signed : (
open CWE CWE.CoercionExamples in UnsignedToSignedError (wrapping unsignedByte signedByte) 255
) :=
CWE.CoercionExamples.large_unsigned_to_signed

theorem coercion_signed_attribution : (
open CWE CWE.CoercionExamples in IntegerCoercionError (wrapping signedByte unsignedByte) (-1)
) :=
CWE.CoercionExamples.signed_conversion_attribution

theorem coercion_unsigned_attribution : (
open CWE CWE.CoercionExamples in IntegerCoercionError (wrapping unsignedByte signedByte) 255
) :=
CWE.CoercionExamples.unsigned_conversion_attribution

theorem coercion_fitting_values : (
open CWE CWE.CoercionExamples in ∀ (source target : IntegerPrimitive) input, target.range.Contains input → ¬ IntegerCoercionError (wrapping source target) input
) :=
CWE.CoercionExamples.fitting_values_are_preserved

theorem coercion_positive_to_unsigned : (
open CWE CWE.CoercionExamples in ¬ SignedToUnsignedError (wrapping signedByte unsignedByte) 7
) :=
CWE.CoercionExamples.positive_signed_value_is_not_a_signedness_error

theorem coercion_small_to_signed : (
open CWE CWE.CoercionExamples in ¬ UnsignedToSignedError (wrapping unsignedByte signedByte) 7
) :=
CWE.CoercionExamples.small_unsigned_value_is_not_a_signedness_error

theorem coercion_impossible_source : (
open CWE CWE.CoercionExamples in ¬ SignedToUnsignedError (wrapping signedByte unsignedByte) (-129)
) :=
CWE.CoercionExamples.impossible_source_is_outside_scope

theorem coercion_approved_modulo : (
open CWE CWE.CoercionExamples in ∀ input, ¬ SignedToUnsignedError intentionalModulo input
) :=
CWE.CoercionExamples.approved_modular_cast_is_not_an_error

theorem coercion_sign_extension_signed : (
open CWE CWE.CoercionExamples in UnexpectedSignExtension (extendingSign unsignedByte signedWord) 128
) :=
CWE.CoercionExamples.sign_extension_into_signed_is_unexpected

theorem coercion_sign_extension_unsigned : (
open CWE CWE.CoercionExamples in UnexpectedSignExtension (extendingSign unsignedByte unsignedWord) 128
) :=
CWE.CoercionExamples.sign_extension_into_unsigned_is_unexpected

theorem coercion_extension_attribution : (
open CWE CWE.CoercionExamples in IntegerCoercionError (extendingSign unsignedByte signedWord) 128
) :=
CWE.CoercionExamples.sign_extension_attribution

theorem coercion_correct_signed_widening : (
open CWE CWE.CoercionExamples in ¬ UnexpectedSignExtension (extendingSign signedByte signedWord) (-128)
) :=
CWE.CoercionExamples.correct_signed_widening_is_not_an_error

theorem coercion_other_widening : (
open CWE CWE.CoercionExamples in IntegerCoercionError otherWidening 128 ∧ ¬ UnexpectedSignExtension otherWidening 128
) :=
CWE.CoercionExamples.other_widening_error_is_not_sign_extension

theorem coercion_truncation_overlap : (
open CWE CWE.CoercionExamples in SignedToUnsignedError (wrapping signedWord unsignedByte) (-1) ∧ NumericTruncation (wrapping signedWord unsignedByte).numeric (-1)
) :=
CWE.CoercionExamples.signedness_error_can_also_truncate

theorem coercion_extension_not_truncation : (
open CWE CWE.CoercionExamples in ¬ NumericTruncation (extendingSign unsignedByte signedWord).numeric 128
) :=
CWE.CoercionExamples.sign_extension_is_not_narrowing

theorem coercion_checked_all_inputs : (
open CWE CWE.CoercionExamples in ∀ source target input, ¬ IntegerCoercionError (checked source target) input
) :=
CWE.CoercionExamples.checked_all_inputs_correct

theorem coercion_checked_all_subtypes : (
open CWE CWE.CoercionExamples in ∀ source target input, ¬ SignedToUnsignedError (checked source target) input ∧ ¬ UnsignedToSignedError (checked source target) input ∧ ¬ UnexpectedSignExtension (checked source target) input
) :=
CWE.CoercionExamples.checked_all_inputs_exclude_signedness

theorem coercion_bit_pattern_range : (
open CWE CWE.CoercionExamples in ∀ (primitive : IntegerPrimitive) value, 0 ≤ primitive.unsignedBits value ∧ primitive.unsignedBits value < primitive.modulus
) :=
CWE.IntegerPrimitive.unsignedBits_bounded

theorem case_681_other_widening_without_sign_errors : (
open CWE CWE.CoercionExamples in IncorrectNumericConversion otherWidening.numeric 128 ∧ ¬ UnexpectedSignExtension otherWidening 128 ∧ ¬ SignedToUnsignedError otherWidening 128 ∧ ¬ UnsignedToSignedError otherWidening 128
) :=
open CWE CWE.CoercionExamples in by
  refine ⟨other_widening_error_is_not_sign_extension.1, other_widening_error_is_not_sign_extension.2, ?_, ?_⟩
  · intro h
    cases h.2.1
  · intro h
    apply h.2.2.2
    constructor <;> decide

end VulnologyTests.Proofs.IntegerCoercionExamples
