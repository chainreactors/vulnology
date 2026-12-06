import VulnologyExamples.ExceptionCheckExamples

namespace VulnologyTests.Proofs.ExceptionCheckExamples

theorem exception_check_correct_handling_wrong : (
open CWE CWE.ExceptionExamples CWE.ExceptionCheckExamples in Decision.Correct ((checks wrongResponse).holds (some .denied) .denied) ((checks wrongResponse).check (some .denied) .denied) ∧ ImproperExceptionalConditionHandling (handling wrongResponse) (some .denied)
) :=
CWE.ExceptionCheckExamples.detected_but_wrongly_handled

theorem exception_check_anticipation_binding : (
open CWE CWE.ExceptionExamples CWE.ExceptionCheckExamples in ImproperExceptionalConditionManagement missingAnticipation none
) :=
CWE.ExceptionCheckExamples.missing_check_binds_to_anticipation

theorem exception_required_catch_binding : (
open CWE CWE.ExceptionExamples CWE.ExceptionCheckExamples in ImproperExceptionalConditionHandling ((exceptions uncaught).handling (fun _ _ => True) (fun _ _ => True)) (some .denied)
) :=
CWE.ExceptionCheckExamples.required_catch_promotes

theorem exception_permitted_propagation : (
open CWE CWE.ExceptionExamples CWE.ExceptionCheckExamples in ∀ call, ¬ ImproperExceptionalConditionHandling ((exceptions uncaught).handling (fun _ _ => True) (fun _ _ => False)) call
) :=
CWE.ExceptionCheckExamples.permitted_propagation_has_no_catch_policy_failure

end VulnologyTests.Proofs.ExceptionCheckExamples
