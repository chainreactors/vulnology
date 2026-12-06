import VulnologyExamples.ReturnValueExamples

namespace VulnologyTests.Proofs.ReturnValueExamples

theorem return_unchecked_success : (
open CWE CWE.ReturnExamples in UncheckedReturnValue (fromCheck unchecked) (some 0)
) :=
CWE.ReturnExamples.unchecked_success

theorem return_unchecked_error : (
open CWE CWE.ReturnExamples in UncheckedReturnValue (fromCheck unchecked) (some (-1))
) :=
CWE.ReturnExamples.unchecked_failure

theorem return_missed_error : (
open CWE CWE.ReturnExamples in IncorrectReturnValueCheck (fromCheck wrong) (some (-1))
) :=
CWE.ReturnExamples.comparison_misses_failure

theorem return_performed_check : (
open CWE CWE.ReturnExamples in ¬ UncheckedReturnValue (fromCheck wrong) (some (-1))
) :=
CWE.ReturnExamples.comparison_was_performed

theorem return_absent_check_not_incorrect : (
open CWE CWE.ReturnExamples in ¬ IncorrectReturnValueCheck (fromCheck unchecked) (some (-1))
) :=
CWE.ReturnExamples.missing_check_not_performed

theorem return_correct_decision : (
open CWE CWE.ReturnExamples in ∀ call value, Decision.Correct ((fromCheck repaired).exceptional call value) ((fromCheck repaired).check call value)
) :=
CWE.ReturnExamples.repaired_checks

theorem return_repaired : (
open CWE CWE.ReturnExamples in ∀ call, ¬ UncheckedReturnValue (fromCheck repaired) call ∧ ¬ IncorrectReturnValueCheck (fromCheck repaired) call
) :=
CWE.ReturnExamples.repaired_excludes_return_defects

theorem return_unexpected_retry : (
open CWE CWE.ReturnExamples in UnexpectedReturnValue (unexpected wrong) (some 1)
) :=
CWE.ReturnExamples.unexpected_retry

theorem return_unchecked_retry : (
open CWE CWE.ReturnExamples in UnexpectedReturnValue (unexpected unchecked) (some 1)
) :=
CWE.ReturnExamples.unchecked_retry

theorem return_unexpected_repaired : (
open CWE CWE.ReturnExamples in ∀ call, ¬ UnexpectedReturnValue (unexpected repaired) call
) :=
CWE.ReturnExamples.repaired_excludes_unexpected

theorem return_invalid_distinct : (
open CWE CWE.ReturnExamples in ¬ UnexpectedReturnValue (unexpected unchecked) (some 99)
) :=
CWE.ReturnExamples.invalid_not_unexpected

theorem return_expected_error : (
open CWE CWE.ReturnExamples in ¬ UnexpectedReturnValue (unexpected unchecked) (some (-1))
) :=
CWE.ReturnExamples.expected_failure_not_unexpected

theorem return_no_value : (
open CWE CWE.ReturnExamples in ∀ check, ¬ UncheckedReturnValue (fromCheck check) none ∧ ¬ IncorrectReturnValueCheck (fromCheck check) none ∧ ¬ UnexpectedReturnValue (unexpected check) none
) :=
CWE.ReturnExamples.no_return_no_defect

theorem return_no_check_required : (
open CWE CWE.ReturnExamples in ∀ call, ¬ UncheckedReturnValue noCheckRequired call
) :=
CWE.ReturnExamples.pure_result_needs_no_error_check

theorem return_outside_scope : (
open CWE CWE.ReturnExamples in ∀ call, ¬ UncheckedReturnValue outOfScope call
) :=
CWE.ReturnExamples.outside_scope_excluded

theorem return_false_alarm_distinct : (
open CWE CWE.ReturnExamples in ¬ IncorrectReturnValueCheck (fromCheck (fun _ => some true)) (some 0)
) :=
CWE.ReturnExamples.false_alarm_is_not_missed_error

theorem return_success_not_general_safety : (
open CWE CWE.ReturnExamples in ¬ IncorrectReturnValueCheck (fromCheck wrong) (some 0) ∧ IncorrectReturnValueCheck (fromCheck wrong) (some (-1))
) :=
CWE.ReturnExamples.successful_call_does_not_prove_check_correct

theorem return_different_calls_both : (
open CWE CWE.ReturnExamples in UncheckedReturnValue (fromCheck mixed) (some 0) ∧ IncorrectReturnValueCheck (fromCheck mixed) (some (-1))
) :=
CWE.ReturnExamples.different_calls_can_have_both_defects

end VulnologyTests.Proofs.ReturnValueExamples
