import Vulnology.CWE.PlatformBehavior

namespace CWE

/-- The desired platforms and the component's observable functionality are
selected for this dependency and product. -/
def UseOfPlatformDependentThirdPartyComponent (functionality : PlatformBehavior P I O)
    (relies thirdParty : Prop) : Prop := relies ∧ thirdParty ∧ functionality.varies

theorem equivalent_functionality_excludes_1103 {m : PlatformBehavior P I O} (relies thirdParty)
    (equivalent : ∀ p q i o, m.considered p → m.considered q → m.admissible i →
      (m.offers p i o ↔ m.offers q i o)) : ¬ UseOfPlatformDependentThirdPartyComponent m relies thirdParty :=
  fun h => (m.uniform_iff.mpr equivalent) h.2.2

end CWE
