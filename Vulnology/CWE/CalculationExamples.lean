import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.IntegerEvaluation
import Vulnology.CWE.CWE190IntegerOverflow
import Vulnology.CWE.CWE191IntegerUnderflow
import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE193OffByOne

namespace CWE.CalculationExamples

open IntegerEvaluation

def unsignedByte : IntegerRange := ⟨0, 255, by decide⟩
def signedByte : IntegerRange := ⟨-128, 127, by decide⟩

theorem unsigned_overflow : IntegerOverflow (exactWrap unsignedByte) 256 :=
  ⟨trivial, by decide, some 0, rfl, by decide⟩

theorem signed_overflow : IntegerOverflow (exactWrap signedByte) 128 :=
  ⟨trivial, by decide, some (-128), rfl, by decide⟩

theorem used_overflow_is_incorrect_calculation :
    IncorrectCalculation (exactWrap unsignedByte).calculation 256 := by
  apply integerOverflow_implies_incorrectCalculation unsigned_overflow
  intro result produced
  exact ⟨.resourceManagement, rfl, produced⟩

theorem unused_error_is_not_pillar :
    IntegerOverflow (exactWrap unsignedByte false) 256 ∧
      ¬ IncorrectCalculation (exactWrap unsignedByte false).calculation 256 := by
  refine ⟨⟨trivial, by decide, some 0, rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, _, _, _, impossible, _⟩
  cases impossible

theorem intentional_wrap_is_correct (range : IntegerRange) (input : Int) :
    ¬ IntegerOverflow (intentionalWrap range) input := by
  rintro ⟨_, _, result, produced, wrong⟩
  exact wrong produced

theorem checked_rejection_is_correct (range : IntegerRange) (input : Int) :
    ¬ IntegerOverflow (checked range) input := by
  rintro ⟨_, _, result, produced, wrong⟩
  exact wrong produced

abbrev subtraction (range : IntegerRange) : IntegerSubtraction Int where
  integer := exactWrap range
  left := fun result => result + 1
  right := fun _ => 1
  exactSubtraction := by intro result; change result = result + 1 - 1; omega

theorem unsigned_subtraction_underflow : IntegerUnderflow (subtraction unsignedByte) (-1) :=
  ⟨trivial, by decide, 255, rfl, by decide, by decide⟩

theorem signed_subtraction_underflow : IntegerUnderflow (subtraction signedByte) (-129) :=
  ⟨trivial, by decide, 127, rfl, by decide, by decide⟩

theorem underflow_is_not_upper_overflow :
    ¬ IntegerOverflow (subtraction unsignedByte).integer (-1) := by
  rintro ⟨_, impossible, _⟩
  change (255 : Int) < -1 at impossible
  omega

abbrev rawDivision : Division Int Int where
  inScope := fun _ => True
  executed := fun input numerator denominator => numerator = 10 ∧ denominator = input
  isZero := fun value => value = 0

abbrev guardedDivision : Division Int Int where
  inScope := fun _ => True
  executed := fun input numerator denominator =>
    numerator = 10 ∧ denominator = input ∧ input ≠ 0
  isZero := fun value => value = 0

theorem actual_zero_division : DivideByZero rawDivision 0 :=
  ⟨trivial, 10, 0, ⟨rfl, rfl⟩, rfl⟩

theorem guarded_division_safe (input : Int) : ¬ DivideByZero guardedDivision input := by
  apply nonzeroDivisors_exclude_divideByZero
  rintro request numerator denominator _ ⟨_, rfl, nonzero⟩
  exact nonzero

abbrev narrowing : NumericConversion Int Int where
  calculation := {
    inScope := fun _ => True
    produced := fun input result => result = unsignedByte.wrap input
    correct := fun input result => result = input
    consumed := fun _ _ _ => False }
  sourceValue := id
  sourceBits := fun _ => 16
  targetBits := fun _ => 8
  preservesData := fun input result => result = input

theorem narrowing_loses_data : NumericTruncation narrowing 256 :=
  ⟨trivial, by decide, 0, rfl, by decide, by decide⟩

theorem truncation_is_conversion_error : IncorrectNumericConversion narrowing 256 :=
  numericTruncation_implies_incorrectNumericConversion narrowing_loses_data

theorem narrowing_without_loss_is_not_truncation : ¬ NumericTruncation narrowing 7 := by
  rintro ⟨_, _, result, produced, lost, _⟩
  have equal : result = 7 := produced
  exact lost equal

abbrev wrongWidening : NumericConversion Unit Int where
  calculation := {
    inScope := fun _ => True
    produced := fun _ result => result = -1
    correct := fun _ result => result = 255
    consumed := fun _ _ _ => False }
  sourceValue := fun _ => 255
  sourceBits := fun _ => 8
  targetBits := fun _ => 16
  preservesData := fun _ result => result = 255

theorem conversion_error_need_not_narrow :
    IncorrectNumericConversion wrongWidening () ∧ ¬ NumericTruncation wrongWidening () := by
  refine ⟨⟨trivial, -1, rfl, by decide⟩, ?_⟩
  rintro ⟨_, impossible, _⟩
  exact (by decide : ¬ (16 < 8)) impossible

abbrev bound (delta : Int) : BoundCalculation Int where
  calculation := {
    inScope := fun _ => True
    produced := fun input result => result = input + delta
    correct := fun input result => result = input
    consumed := fun input result _ => result = input + delta }
  expected := id
  correctBound := by intro _ _; rfl

theorem too_large_bound (input : Int) : OffByOne (bound 1) input :=
  ⟨trivial, input + 1, Or.inl rfl, Or.inl rfl⟩

theorem too_small_bound (input : Int) : OffByOne (bound (-1)) input :=
  ⟨trivial, input - 1, Or.inl (by omega), Or.inr rfl⟩

theorem two_is_not_one : ¬ OffByOne (bound 2) 10 := by
  rintro ⟨_, value, (produced | ⟨_, used⟩), difference⟩
  · change value = 10 + 2 at produced
    change value = 10 + 1 ∨ value = 10 - 1 at difference
    omega
  · change value = 10 + 2 at used
    change value = 10 + 1 ∨ value = 10 - 1 at difference
    omega

end CWE.CalculationExamples
