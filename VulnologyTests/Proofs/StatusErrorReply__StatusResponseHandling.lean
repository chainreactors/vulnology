import Vulnology.CWE.StatusErrorReply
import Vulnology.CWE.StatusResponseHandling

namespace VulnologyTests.Proofs.StatusErrorReply__StatusResponseHandling

theorem case_392_failure_acknowledgment_satisfies_the_handler_contract : (
open CWE CWE.StatusExamples in
  let run := execute (fun _ => Status.ok)
  MissingReportOfErrorCondition (producer run) .failed ∧ ¬ ImproperExceptionalConditionHandling
    (responseHandling (fun c => (run c).status) (fun _ reply => reply = .ok)) .failed
) :=
open CWE CWE.StatusExamples in by
  refine ⟨acknowledged_failure, correctResponses_exclude_exceptionalHandlingFailure ?_⟩
  rintro _ action _ ⟨_, same⟩
  exact ⟨.ok, same, rfl⟩

end VulnologyTests.Proofs.StatusErrorReply__StatusResponseHandling
