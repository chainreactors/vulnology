import Vulnology.CWE.ReferenceChoice

namespace VulnologyTests.Proofs.ReferenceChoice

theorem case_610_effective_choice_can_reverse : (
open CWE in ∀ (canSupply : Bool → Prop) (effective : Bool → Option Nat) (a b : Bool), EffectiveChoice.Changes canSupply effective a b → EffectiveChoice.Changes canSupply effective b a
) :=
fun _ _ _ _ h => h.reverse

end VulnologyTests.Proofs.ReferenceChoice
