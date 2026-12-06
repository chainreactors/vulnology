import Vulnology.CWE.StatusErrorReply
import Vulnology.CWE.StatusResponseDocument

namespace VulnologyTests.Proofs.StatusErrorReply__StatusResponseDocument

theorem case_392_published_acknowledgment_contract_admits_the_reply : (
open CWE CWE.StatusExamples in
  let run := execute (fun _ => Status.ok)
  MissingReportOfErrorCondition (producer run) .failed ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality
    (responseDocument (fun c => (run c).status) (fun _ => True) (fun _ status => status = .ok)) .failed
) :=
open CWE CWE.StatusExamples in by
  refine ⟨acknowledged_failure, SpecifiedBehavior.conforming_published_specifications_exclude_violation ?_⟩
  intro doc _
  apply SpecifiedBehavior.conforming_performances_exclude_violation
  rintro _ _ reply _ ⟨_, same⟩
  exact same.symm

end VulnologyTests.Proofs.StatusErrorReply__StatusResponseDocument
