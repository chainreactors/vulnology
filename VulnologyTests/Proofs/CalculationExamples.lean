import VulnologyExamples.CalculationExamples

namespace VulnologyTests.Proofs.CalculationExamples

theorem numeric_unsigned_overflow : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerOverflow (exactWrap unsignedByte) 256
) :=
CWE.CalculationExamples.unsigned_overflow

theorem numeric_signed_overflow : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerOverflow (exactWrap signedByte) 128
) :=
CWE.CalculationExamples.signed_overflow

theorem numeric_used_result : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IncorrectCalculation (exactWrap unsignedByte).calculation 256
) :=
CWE.CalculationExamples.used_overflow_is_incorrect_calculation

theorem numeric_unused_result : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerOverflow (exactWrap unsignedByte false) 256 ∧ ¬ IncorrectCalculation (exactWrap unsignedByte false).calculation 256
) :=
CWE.CalculationExamples.unused_error_is_not_pillar

theorem numeric_intentional_wrap : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ range input, ¬ IntegerOverflow (intentionalWrap range) input
) :=
CWE.CalculationExamples.intentional_wrap_is_correct

theorem numeric_checked_rejection : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ range input, ¬ IntegerOverflow (checked range) input
) :=
CWE.CalculationExamples.checked_rejection_is_correct

theorem numeric_unsigned_underflow : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerUnderflow (subtraction unsignedByte) (-1)
) :=
CWE.CalculationExamples.unsigned_subtraction_underflow

theorem numeric_signed_underflow : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IntegerUnderflow (subtraction signedByte) (-129)
) :=
CWE.CalculationExamples.signed_subtraction_underflow

theorem numeric_underflow_not_overflow : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ¬ IntegerOverflow (subtraction unsignedByte).integer (-1)
) :=
CWE.CalculationExamples.underflow_is_not_upper_overflow

theorem numeric_zero_division : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in DivideByZero rawDivision 0
) :=
CWE.CalculationExamples.actual_zero_division

theorem numeric_guarded_division : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ input, ¬ DivideByZero guardedDivision input
) :=
CWE.CalculationExamples.guarded_division_safe

theorem numeric_lossy_narrowing : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in NumericTruncation narrowing 256
) :=
CWE.CalculationExamples.narrowing_loses_data

theorem numeric_truncation_attribution : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IncorrectNumericConversion narrowing 256
) :=
CWE.CalculationExamples.truncation_is_conversion_error

theorem numeric_lossless_narrowing : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ¬ NumericTruncation narrowing 7
) :=
CWE.CalculationExamples.narrowing_without_loss_is_not_truncation

theorem numeric_widening_error : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in IncorrectNumericConversion wrongWidening () ∧ ¬ NumericTruncation wrongWidening ()
) :=
CWE.CalculationExamples.conversion_error_need_not_narrow

theorem numeric_bound_plus_one : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ input, OffByOne (bound 1) input
) :=
CWE.CalculationExamples.too_large_bound

theorem numeric_bound_minus_one : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ input, OffByOne (bound (-1)) input
) :=
CWE.CalculationExamples.too_small_bound

theorem numeric_bound_not_two : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ¬ OffByOne (bound 2) 10
) :=
CWE.CalculationExamples.two_is_not_one

theorem numeric_range_wrap : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ (range : IntegerRange) value, range.Contains (range.wrap value)
) :=
CWE.IntegerRange.wrap_in_range

theorem numeric_range_identity : (
open CWE CWE.CalculationExamples CWE.IntegerEvaluation in ∀ (range : IntegerRange) value, range.Contains value → range.wrap value = value
) :=
CWE.IntegerRange.wrap_eq_self

theorem case_190_to_682 : (
open CWE in ∀ {Request : Type} {m : IntegerCalculation Request} {q : Request}, IntegerOverflow m q → (∀ result, m.calculation.produced q result → ∃ use, m.calculation.consumed q result use) → IncorrectCalculation m.calculation q
) :=
CWE.integerOverflow_implies_incorrectCalculation

end VulnologyTests.Proofs.CalculationExamples
