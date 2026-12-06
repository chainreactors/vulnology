import VulnologyTests.Assert
import VulnologyExamples.CalculationExamples

namespace VulnologyTests.Rejections.CalculationExamples

-- numeric-unused-pillar-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IncorrectCalculation (exactWrap unsignedByte false).calculation 256
) :=
CWE.CalculationExamples.used_overflow_is_incorrect_calculation

-- numeric-intentional-error-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerOverflow (intentionalWrap unsignedByte) 256
) :=
CWE.CalculationExamples.unsigned_overflow

-- numeric-checked-error-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerOverflow (checked unsignedByte) 256
) :=
CWE.CalculationExamples.unsigned_overflow

-- numeric-underflow-overflow-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerOverflow (subtraction unsignedByte).integer (-1)
) :=
CWE.CalculationExamples.unsigned_overflow

-- numeric-lossless-loss-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in NumericTruncation narrowing 7
) :=
CWE.CalculationExamples.narrowing_loses_data

-- numeric-widening-truncation-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in NumericTruncation wrongWidening ()
) :=
CWE.CalculationExamples.narrowing_loses_data

-- numeric-guarded-zero-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in DivideByZero guardedDivision 0
) :=
CWE.CalculationExamples.actual_zero_division

-- numeric-two-is-one-overclaim
expect_proof_error
example : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in OffByOne (bound 2) 10
) :=
CWE.CalculationExamples.too_large_bound 10

end VulnologyTests.Rejections.CalculationExamples
