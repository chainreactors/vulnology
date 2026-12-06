import VulnologyTests.Assert
import VulnologyExamples.WrapAroundExamples

namespace VulnologyTests.Rejections.WrapAroundExamples

-- wrap-around-reject-approved-as-error
expect_proof_error
example : (
open CWE CWE.WrapAroundExamples in WrapAroundError intendedModulo ()
) :=
CWE.WrapAroundExamples.unsigned_increment_wraps

-- wrap-around-reject-unexecuted-as-error
expect_proof_error
example : (
open CWE CWE.WrapAroundExamples in WrapAroundError (increment byte 255 1 false) ()
) :=
CWE.WrapAroundExamples.unsigned_increment_wraps

-- wrap-around-reject-missing-as-undefined
expect_proof_error
example : (
open CWE CWE.WrapAroundExamples in WrapAroundError (withoutNumericResult false) ()
) :=
CWE.WrapAroundExamples.known_undefined_increment

-- wrap-around-reject-saturated-as-wrapped
expect_proof_error
example : (
open CWE CWE.WrapAroundExamples in WrapAroundError saturating ()
) :=
CWE.WrapAroundExamples.known_undefined_increment

-- wrap-around-reject-within-range-as-wrapped
expect_proof_error
example : (
open CWE CWE.WrapAroundExamples in WrapAroundError (increment byte 254 1) ()
) :=
CWE.WrapAroundExamples.unsigned_increment_wraps

-- wrap-around-reject-unused-as-pillar
expect_proof_error
example : (
open CWE CWE.WrapAroundExamples in IncorrectCalculation (increment byte 255 1).integer.calculation ()
) :=
CWE.WrapAroundExamples.used_wrap_supplies_incorrect_calculation

end VulnologyTests.Rejections.WrapAroundExamples
