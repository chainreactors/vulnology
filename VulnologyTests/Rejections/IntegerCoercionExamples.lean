import VulnologyTests.Assert
import VulnologyExamples.IntegerCoercionExamples

namespace VulnologyTests.Rejections.IntegerCoercionExamples

-- coercion-positive-error-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in SignedToUnsignedError (wrapping signedByte unsignedByte) 7
) :=
CWE.CoercionExamples.negative_signed_to_unsigned

-- coercion-small-error-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in UnsignedToSignedError (wrapping unsignedByte signedByte) 7
) :=
CWE.CoercionExamples.large_unsigned_to_signed

-- coercion-impossible-value-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in SignedToUnsignedError (wrapping signedByte unsignedByte) (-129)
) :=
CWE.CoercionExamples.negative_signed_to_unsigned

-- coercion-approved-error-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in SignedToUnsignedError intentionalModulo (-1)
) :=
CWE.CoercionExamples.negative_signed_to_unsigned

-- coercion-correct-extension-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in UnexpectedSignExtension (extendingSign signedByte signedWord) (-128)
) :=
CWE.CoercionExamples.sign_extension_into_signed_is_unexpected

-- coercion-other-extension-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in UnexpectedSignExtension otherWidening 128
) :=
by
  refine ⟨?_, by decide, ?_, 129, rfl, ?_, by decide⟩
  · change (0 : Int) ≤ 128 ∧ (128 : Int) ≤ 255
    decide
  · change (128 : Int) ≤ 128
    decide
  · decide

-- coercion-extension-truncation-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in NumericTruncation (extendingSign unsignedByte signedWord).numeric 128
) :=
(CWE.CoercionExamples.signedness_error_can_also_truncate).2

-- coercion-checked-error-overclaim
expect_proof_error
example : (
open CWE CWE.CoercionExamples in IntegerCoercionError (checked signedByte unsignedByte) (-1)
) :=
CWE.CoercionExamples.signed_conversion_attribution

end VulnologyTests.Rejections.IntegerCoercionExamples
