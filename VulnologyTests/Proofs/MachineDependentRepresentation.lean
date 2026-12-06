import Vulnology.CWE.MachineDependentRepresentation

namespace VulnologyTests.Proofs.MachineDependentRepresentation

theorem case_1102_uniform_low_level_constructs : (
open CWE in ∀ {C P I O : Type} {depends : C → Prop} {layout : C → PlatformBehavior P I O} (used : Prop), (∀ c, depends c → ¬ (layout c).varies) → ¬ RelianceOnMachineDependentDataRepresentation used depends layout
) :=
@CWE.uniform_constructs_exclude_1102

end VulnologyTests.Proofs.MachineDependentRepresentation
