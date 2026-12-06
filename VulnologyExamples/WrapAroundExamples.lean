import Vulnology.CWE.CWE128WrapAround
import Vulnology.CWE.IntegerIncrementEvaluation

namespace CWE.WrapAroundExamples

local instance (range : IntegerRange) (value : Int) : Decidable (range.Contains value) :=
  inferInstanceAs (Decidable (range.lower ≤ value ∧ value ≤ range.upper))

def byte : IntegerRange := ⟨0, 255, by decide⟩
def signedByte : IntegerRange := ⟨-128, 127, by decide⟩
abbrev exactResult (exact : Int) (result : Option Int) : Prop := result = some exact
abbrev increment (range : IntegerRange) (before amount : Int) (occurred : Bool := true)
    (used : Bool := false) : IntegerIncrement Unit :=
  .wrapping range before amount exactResult occurred used

theorem unsigned_increment_wraps : WrapAroundError (increment byte 255 1) () :=
  ⟨trivial, rfl, by decide, by decide, by decide, some 0, rfl, rfl, by decide⟩

theorem signed_increment_wraps : WrapAroundError (increment signedByte 127 1) () :=
  ⟨trivial, rfl, by decide, by decide, by decide, some (-128), rfl, by change (-128 : Int) = signedByte.wrap 128; decide, by decide⟩

theorem larger_increment_wraps : WrapAroundError (increment byte 250 10) () :=
  ⟨trivial, rfl, by decide, by decide, by decide, some 4, rfl, rfl, by decide⟩

theorem known_wrap_has_overflow : IntegerOverflow (increment byte 255 1).integer () :=
  wrapAroundError_has_upper_overflow unsigned_increment_wraps

theorem within_range_is_not_wrap : ¬ WrapAroundError (increment byte 254 1) () := by
  rintro ⟨_, _, _, _, above, _⟩
  exact (by decide : ¬ ((255 : Int) < 255)) above

theorem decrement_is_not_positive_wrap : ¬ WrapAroundError (increment byte 0 (-1)) () := by
  rintro ⟨_, _, _, positive, _⟩
  exact (by decide : ¬ ((0 : Int) < -1)) positive

theorem invalid_start_cannot_supply_increment : ¬ WrapAroundError (increment byte 256 1) () := by
  rintro ⟨_, _, valid, _⟩
  exact (by decide : ¬ byte.Contains 256) valid

theorem unused_wrap_does_not_supply_sensitive_use :
    WrapAroundError (increment byte 255 1) () ∧
    ¬ IncorrectCalculation (increment byte 255 1).integer.calculation () := by
  refine ⟨unsigned_increment_wraps, ?_⟩
  rintro ⟨_, _, _, _, _, impossible, _⟩
  cases impossible

theorem used_wrap_supplies_incorrect_calculation :
    IncorrectCalculation (increment byte 255 1 true true).integer.calculation () := by
  apply wrapAroundError_with_sensitive_use
    (show WrapAroundError (increment byte 255 1 true true) () from unsigned_increment_wraps)
  intro result produced
  exact ⟨.resourceManagement, rfl, produced⟩

abbrev intendedModulo := IntegerIncrement.wrapping byte 255 1
  (fun exact result => result = some (byte.wrap exact))

theorem approved_modulo_is_not_error : ¬ WrapAroundError intendedModulo () :=
  approvedIncrementResults_exclude_wrapAroundError (fun _ produced => produced)

theorem overflow_without_actual_increment_is_not_wrap :
    IntegerOverflow (increment byte 255 1 false).integer () ∧
    ¬ WrapAroundError (increment byte 255 1 false) () := by
  refine ⟨known_wrap_has_overflow, ?_⟩
  rintro ⟨_, impossible, _⟩
  cases impossible

/-- Here `none` is an actual checked rejection; it is not undefined evaluation. -/
abbrev rejected : IntegerIncrement Unit where
  integer := (IntegerEvaluation.checked byte).reindex (fun _ => 256)
  before := fun _ => 255
  amount := fun _ => 1
  incremented := fun _ => True
  undefined := fun _ => False
  exactIncrement := fun _ => rfl

theorem checked_rejection_is_not_error : ¬ WrapAroundError rejected () :=
  approvedIncrementResults_exclude_wrapAroundError (fun _ produced => produced)

/-- `none` is only classified as undefined when that fact is separately known. -/
abbrev withoutNumericResult (knownUndefined : Bool) : IntegerIncrement Unit where
  integer := {
    calculation := {
      inScope := fun _ => True
      produced := fun _ result => result = none
      correct := fun _ result => result = some 128
      consumed := fun _ _ _ => False }
    representation := fun _ => signedByte
    exact := fun _ => 128
    producedRepresentable := by intro _ _ impossible; cases impossible }
  before := fun _ => 127
  amount := fun _ => 1
  incremented := fun _ => True
  undefined := fun _ => knownUndefined = true
  exactIncrement := fun _ => rfl

theorem known_undefined_increment : WrapAroundError (withoutNumericResult true) () :=
  ⟨trivial, trivial, by decide, by decide, by decide, none, rfl, rfl, by decide⟩

theorem missing_value_is_not_undefined : ¬ WrapAroundError (withoutNumericResult false) () := by
  rintro ⟨_, _, _, _, _, result, produced, wrapped, _⟩
  change result = none at produced
  subst result
  cases wrapped

/-- Saturation exceeds the exact domain but is not a cyclic result. -/
abbrev saturating : IntegerIncrement Unit :=
  { withoutNumericResult false with integer := {
      (withoutNumericResult false).integer with
      calculation := {
        (withoutNumericResult false).integer.calculation with
        produced := fun _ result => result = some 127 }
      producedRepresentable := by rintro _ value equal; cases equal; change signedByte.Contains 127; decide } }

theorem saturation_is_not_wrap : IntegerOverflow saturating.integer () ∧ ¬ WrapAroundError saturating () := by
  refine ⟨⟨trivial, by decide, some 127, rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, _, _, _, result, produced, wrapped, _⟩
  change result = some 127 at produced
  subst result
  exact (by decide : ¬ ((127 : Int) = -128)) wrapped

end CWE.WrapAroundExamples
