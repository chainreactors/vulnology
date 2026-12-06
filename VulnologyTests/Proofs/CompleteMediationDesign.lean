import Vulnology.CWE.CompleteMediationDesign

namespace VulnologyTests.Proofs.CompleteMediationDesign

theorem case_638_complete_review : (
open CWE CWE.SecureDesign CWE.SecureDesign.CompleteMediation in
∀ {A C U R : Type} (m : Mediation A C U R) (missed : A → Bool) (accesses : List A), (∀ a ∈ accesses, missed a = true ↔ m.missed a) → (∀ a, m.missed a → a ∈ accesses) → (NotUsingCompleteMediation m ↔ underPrinciple (principle missed) accesses)
) :=
@CWE.SecureDesign.CompleteMediation.complete_review_iff

end VulnologyTests.Proofs.CompleteMediationDesign
