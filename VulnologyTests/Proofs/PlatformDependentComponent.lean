import Vulnology.CWE.PlatformDependentComponent

namespace VulnologyTests.Proofs.PlatformDependentComponent

theorem case_1103_equivalent_observable_functionality : (
open CWE in ∀ {P I O : Type} {m : PlatformBehavior P I O} (used external : Prop), (∀ p q i o, m.considered p → m.considered q → m.admissible i → (m.offers p i o ↔ m.offers q i o)) → ¬ UseOfPlatformDependentThirdPartyComponent m used external
) :=
@CWE.equivalent_functionality_excludes_1103

end VulnologyTests.Proofs.PlatformDependentComponent
