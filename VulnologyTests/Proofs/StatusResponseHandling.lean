import Vulnology.CWE.StatusResponseHandling

namespace VulnologyTests.Proofs.StatusResponseHandling

theorem case_393_false_failure_on_ordinary_completion_with_prepared_error_handling : (
open CWE CWE.StatusExamples in
  let run := execute (fun _ => Status.failure)
  let p : ExceptionalConditionManagement Result Result Behavior :=
    ⟨responseHandling (fun c => response (run c).status) (fun r b => intended r b), fun _ _ => True⟩
  WrongStatusCode (reporting run) .complete ∧ ¬ ImproperExceptionalConditionManagement p .complete
) :=
open CWE CWE.StatusExamples in by
  refine ⟨false_failure_changes_action, preparedConditions_exclude_exceptionalManagementFailure ?_⟩
  rintro r unusual
  change r = .failed at unusual
  subst r
  exact ⟨trivial, fun impossible => nomatch impossible⟩

end VulnologyTests.Proofs.StatusResponseHandling
