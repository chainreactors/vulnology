import VulnologyExamples.ReportedReturnExamples

namespace VulnologyTests.Proofs.ReportedReturnExamples

theorem status_return_check_correct : (
open CWE CWE.StatusExamples CWE.ReportedReturnExamples in ∀ report result status, Decision.Correct ((returns report).exceptional result status) ((returns report).check result status)
) :=
CWE.ReportedReturnExamples.report_check_correct

theorem status_producer_wrong_check_correct : (
open CWE CWE.StatusExamples CWE.ReportedReturnExamples in WrongStatusCode (reporting (execute (fun _ => .ok))) .failed ∧ ¬ UncheckedReturnValue (returns (fun _ => .ok)) .failed ∧ ¬ IncorrectReturnValueCheck (returns (fun _ => .ok)) .failed
) :=
CWE.ReportedReturnExamples.producer_wrong_with_correct_return_check

theorem status_producer_correct_check_wrong : (
open CWE CWE.StatusExamples CWE.ReportedReturnExamples in ¬ WrongStatusCode (reporting (execute repaired)) .failed ∧ IncorrectReturnValueCheck ignoringFailure .failed
) :=
CWE.ReportedReturnExamples.producer_correct_with_incorrect_return_check

end VulnologyTests.Proofs.ReportedReturnExamples
