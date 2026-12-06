import Vulnology.CWE.CompleteMediationDesign
import VulnologyExamples.CompleteMediationExamples

namespace CWE.SecureDesign.CompleteMediation

open MediationExamples

private theorem check_second (a : Bool) :
    a = true ↔ (history true none).missed a := by
  cases a with
  | false =>
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (h.2.2 ⟨false, rfl, rfl, rfl⟩)
  | true => exact ⟨fun _ => second_missed, fun _ => rfl⟩

theorem second_access_in_review :
    NotUsingCompleteMediation (history true none) ∧ underPrinciple (principle id) [false, true] :=
  ⟨missed_second_access, (review_iff _ _ _ (fun a _ => check_second a)).mpr
    ⟨true, by decide, (check_second true).mp rfl⟩⟩

theorem only_first_access_in_review :
    NotUsingCompleteMediation (history true none) ∧ ¬ underPrinciple (principle id) [false] := by
  apply missed_outside_review (fun a _ => check_second a) _ missed_second_access
  intro a present wrong
  obtain rfl := List.mem_singleton.mp present
  exact Bool.noConfusion ((check_second false).mpr wrong)

end CWE.SecureDesign.CompleteMediation
