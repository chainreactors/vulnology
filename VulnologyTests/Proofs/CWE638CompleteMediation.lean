import Vulnology.CWE.CWE638CompleteMediation

namespace VulnologyTests.Proofs.CWE638CompleteMediation

theorem case_638_every_protected_use : (
∀ {A C U R : Type} (m : CWE.Mediation A C U R), ¬ CWE.NotUsingCompleteMediation m ↔ ∀ a, m.requiresCheck a → m.accessed a → m.covered a
) :=
@CWE.completeMediation_iff

end VulnologyTests.Proofs.CWE638CompleteMediation
