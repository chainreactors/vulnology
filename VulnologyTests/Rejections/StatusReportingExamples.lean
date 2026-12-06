import VulnologyTests.Assert
import VulnologyExamples.StatusReportingExamples

namespace VulnologyTests.Rejections.StatusReportingExamples

-- status-false-success-safety-overclaim
expect_proof_error
example : (
open CWE CWE.StatusExamples in ¬ WrongStatusCode (reporting (execute (fun _ => .ok))) .failed
) :=
CWE.StatusExamples.repaired_excludes_wrong_status _

-- status-no-consumption-overclaim
expect_proof_error
example : (
open CWE CWE.StatusExamples in WrongStatusCode (reporting unconsumed) .failed
) :=
CWE.StatusExamples.false_success_changes_action

-- status-truthful-retry-overclaim
expect_proof_error
example : (
open CWE CWE.StatusExamples in WrongStatusCode (reporting (execute (fun _ => .retry))) .failed
) :=
CWE.StatusExamples.false_success_changes_action

end VulnologyTests.Rejections.StatusReportingExamples
