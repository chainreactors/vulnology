import VulnologyExamples.StatusReportingExamples

namespace VulnologyTests.Proofs.StatusReportingExamples

theorem status_producer_accurate : (
open CWE CWE.StatusExamples in ∀ result, accurate result (repaired result)
) :=
CWE.StatusExamples.repaired_reports_truthfully

theorem status_repaired : (
open CWE CWE.StatusExamples in ∀ call, ¬ WrongStatusCode (reporting (execute repaired)) call
) :=
CWE.StatusExamples.repaired_excludes_wrong_status

theorem status_false_success : (
open CWE CWE.StatusExamples in WrongStatusCode (reporting (execute (fun _ => .ok))) .failed
) :=
CWE.StatusExamples.false_success_changes_action

theorem status_false_failure : (
open CWE CWE.StatusExamples in WrongStatusCode (reporting (execute (fun _ => .failure))) .complete
) :=
CWE.StatusExamples.false_failure_changes_action

theorem status_truthful_retry : (
open CWE CWE.StatusExamples in ¬ WrongStatusCode (reporting (execute (fun _ => .retry))) .failed
) :=
CWE.StatusExamples.accurate_retry_is_not_wrong_status

theorem status_same_response : (
open CWE CWE.StatusExamples in ¬ WrongStatusCode (reporting (execute (fun _ => .diagnostic))) .failed
) :=
CWE.StatusExamples.inaccurate_but_same_response

theorem status_no_consumption : (
open CWE CWE.StatusExamples in ¬ WrongStatusCode (reporting unconsumed) .failed
) :=
CWE.StatusExamples.report_alone_is_not_consumption

theorem status_consumer_error_distinct : (
open CWE CWE.StatusExamples in ¬ WrongStatusCode truthfulWrongConsumer .failed
) :=
CWE.StatusExamples.truthful_report_is_not_producer_error

theorem status_no_execution : (
open CWE CWE.StatusExamples in ¬ WrongStatusCode { reporting (execute (fun _ => .ok)) with executed := fun _ _ => False } .failed
) :=
CWE.StatusExamples.no_execution_no_attribution

end VulnologyTests.Proofs.StatusReportingExamples
