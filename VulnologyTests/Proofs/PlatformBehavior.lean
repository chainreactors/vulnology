import Vulnology.CWE.PlatformBehavior

namespace VulnologyTests.Proofs.PlatformBehavior

theorem platform_observable_equivalence : (
open CWE in ∀ {P I O : Type} (m : PlatformBehavior P I O), ¬ m.varies ↔ ∀ p q i o, m.considered p → m.considered q → m.admissible i → (m.offers p i o ↔ m.offers q i o)
) :=
@CWE.PlatformBehavior.uniform_iff

end VulnologyTests.Proofs.PlatformBehavior
