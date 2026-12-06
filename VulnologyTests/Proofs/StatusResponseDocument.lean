import VulnologyExamples.StatusReportingExamples
import Vulnology.CWE.StatusResponseDocument

namespace VulnologyTests.Proofs.StatusResponseDocument

theorem case_393_failed_call_outside_the_published_success_contract : (
open CWE CWE.StatusExamples in
  let run := execute (fun _ => Status.ok)
  WrongStatusCode (reporting run) .failed ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality
    (responseDocument (fun c => response (run c).status) (· = .complete) intended) .failed
) :=
open CWE CWE.StatusExamples in by
  refine ⟨false_success_changes_action, SpecifiedBehavior.conforming_published_specifications_exclude_violation ?_⟩
  intro doc _
  apply SpecifiedBehavior.absent_specifications_exclude_attribution
  rintro _ result ⟨known, complete⟩
  exact Result.noConfusion (known.trans complete)

end VulnologyTests.Proofs.StatusResponseDocument
