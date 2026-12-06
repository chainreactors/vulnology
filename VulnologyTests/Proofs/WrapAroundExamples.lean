import VulnologyExamples.WrapAroundExamples

namespace VulnologyTests.Proofs.WrapAroundExamples

theorem wrap_around_unsigned_increment_wraps : (
open CWE CWE.WrapAroundExamples in WrapAroundError (increment byte 255 1) ()
) :=
CWE.WrapAroundExamples.unsigned_increment_wraps

theorem wrap_around_signed_increment_wraps : (
open CWE CWE.WrapAroundExamples in WrapAroundError (increment signedByte 127 1) ()
) :=
CWE.WrapAroundExamples.signed_increment_wraps

theorem wrap_around_larger_increment_wraps : (
open CWE CWE.WrapAroundExamples in WrapAroundError (increment byte 250 10) ()
) :=
CWE.WrapAroundExamples.larger_increment_wraps

theorem wrap_around_known_wrap_has_overflow : (
open CWE CWE.WrapAroundExamples in IntegerOverflow (increment byte 255 1).integer ()
) :=
CWE.WrapAroundExamples.known_wrap_has_overflow

theorem wrap_around_within_range_is_not_wrap : (
open CWE CWE.WrapAroundExamples in ¬ WrapAroundError (increment byte 254 1) ()
) :=
CWE.WrapAroundExamples.within_range_is_not_wrap

theorem wrap_around_decrement_is_not_positive_wrap : (
open CWE CWE.WrapAroundExamples in ¬ WrapAroundError (increment byte 0 (-1)) ()
) :=
CWE.WrapAroundExamples.decrement_is_not_positive_wrap

theorem wrap_around_invalid_start_cannot_supply_increment : (
open CWE CWE.WrapAroundExamples in ¬ WrapAroundError (increment byte 256 1) ()
) :=
CWE.WrapAroundExamples.invalid_start_cannot_supply_increment

theorem wrap_around_unused_wrap_does_not_supply_sensitive_use : (
open CWE CWE.WrapAroundExamples in WrapAroundError (increment byte 255 1) () ∧
    ¬ IncorrectCalculation (increment byte 255 1).integer.calculation ()
) :=
CWE.WrapAroundExamples.unused_wrap_does_not_supply_sensitive_use

theorem wrap_around_used_wrap_supplies_incorrect_calculation : (
open CWE CWE.WrapAroundExamples in IncorrectCalculation (increment byte 255 1 true true).integer.calculation ()
) :=
CWE.WrapAroundExamples.used_wrap_supplies_incorrect_calculation

theorem wrap_around_approved_modulo_is_not_error : (
open CWE CWE.WrapAroundExamples in ¬ WrapAroundError intendedModulo ()
) :=
CWE.WrapAroundExamples.approved_modulo_is_not_error

theorem wrap_around_overflow_without_actual_increment_is_not_wrap : (
open CWE CWE.WrapAroundExamples in IntegerOverflow (increment byte 255 1 false).integer () ∧
    ¬ WrapAroundError (increment byte 255 1 false) ()
) :=
CWE.WrapAroundExamples.overflow_without_actual_increment_is_not_wrap

theorem wrap_around_checked_rejection_is_not_error : (
open CWE CWE.WrapAroundExamples in ¬ WrapAroundError rejected ()
) :=
CWE.WrapAroundExamples.checked_rejection_is_not_error

theorem wrap_around_known_undefined_increment : (
open CWE CWE.WrapAroundExamples in WrapAroundError (withoutNumericResult true) ()
) :=
CWE.WrapAroundExamples.known_undefined_increment

theorem wrap_around_missing_value_is_not_undefined : (
open CWE CWE.WrapAroundExamples in ¬ WrapAroundError (withoutNumericResult false) ()
) :=
CWE.WrapAroundExamples.missing_value_is_not_undefined

theorem wrap_around_saturation_is_not_wrap : (
open CWE CWE.WrapAroundExamples in IntegerOverflow saturating.integer () ∧ ¬ WrapAroundError saturating ()
) :=
CWE.WrapAroundExamples.saturation_is_not_wrap

end VulnologyTests.Proofs.WrapAroundExamples
