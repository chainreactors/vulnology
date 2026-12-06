import Vulnology.CWE.ProtectionEconomy

namespace VulnologyTests.Proofs.ProtectionEconomy

theorem case_637_minimal_for_goal : (
open CWE in ∀ {S D G : Type} {m : MechanismChoice S D G} {s actual goal}, (∀ d, d ≠ actual → m.feasible s d → m.meets s d goal → ¬ m.simpler s d actual) → ¬ UnnecessaryComplexityInProtectionMechanism m s actual goal
) :=
CWE.MechanismChoice.necessary

end VulnologyTests.Proofs.ProtectionEconomy
