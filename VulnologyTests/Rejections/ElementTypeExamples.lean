import VulnologyTests.Assert
import VulnologyExamples.ElementTypeExamples

namespace VulnologyTests.Rejections.ElementTypeExamples

-- element-types-letter-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model repaired) letterClaimingDigit
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-mixed-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model repaired) mixed
) :=
CWE.ElementTypeExamples.one_bad_field

-- element-types-digit-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model raw) digitClaimingLetter
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-value-error-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model wrongValue) digitClaimingLetter
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-allowed-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling flexible letterClaimingDigit
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-unobserved-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling unobserved letterClaimingDigit
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-not-received-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling notReceived letterClaimingDigit
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-outside-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling outside letterClaimingDigit
) :=
CWE.ElementTypeExamples.actual_letter

-- element-types-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling (model raw) letterClaimingDigit
) :=
CWE.ElementTypeExamples.repaired_all_safe CWE.ElementTypeExamples.letterClaimingDigit

-- element-types-claimed-letter-tag-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in typeOf ⟨0, 65, .digit⟩ = .digit
) :=
by decide

-- element-types-claimed-digit-tag-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in typeOf ⟨0, 55, .letter⟩ = .letter
) :=
by decide

-- element-types-no-element-overclaim
expect_proof_error
example : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model wrongValue) []
) :=
CWE.ElementTypeExamples.actual_letter

end VulnologyTests.Rejections.ElementTypeExamples
