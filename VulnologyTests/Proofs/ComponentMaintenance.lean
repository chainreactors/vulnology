import Vulnology.CWE.ComponentMaintenance

namespace VulnologyTests.Proofs.ComponentMaintenance

theorem case_1104_qualified_active_provider : (
open CWE in ∀ {C A : Type} {m : ComponentMaintenance C A} {c a}, m.authorized c a → (m.activeSupport c a ∨ m.activeMaintenance c a) → ¬ UseOfUnmaintainedThirdPartyComponent m c
) :=
@CWE.active_provider_excludes_1104

end VulnologyTests.Proofs.ComponentMaintenance
