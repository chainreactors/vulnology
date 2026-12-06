import Vulnology.CWE.NetworkMessageVolume

namespace VulnologyTests.Proofs.NetworkMessageVolume

theorem case_406_joint_window : (
open CWE CWE.NetworkTrafficBudget in
InsufficientControlOfNetworkMessageVolume exampleWindow true ()
) :=
CWE.NetworkTrafficBudget.joint_volume

theorem case_406_other_actor_at_limit : (
open CWE CWE.NetworkTrafficBudget in
¬ InsufficientControlOfNetworkMessageVolume exampleWindow false ()
) :=
CWE.NetworkTrafficBudget.other_actor_within

theorem case_406_within_budget : (
open CWE CWE.NetworkTrafficBudget in
∀ {A W : Type} [DecidableEq A] {m : NetworkTrafficBudget A W} {a w}, m.volume a w ≤ m.allowance a w → ¬ InsufficientControlOfNetworkMessageVolume m a w
) :=
CWE.NetworkTrafficBudget.bounded

theorem case_406_control_required : (
open CWE CWE.NetworkTrafficBudget in
∀ {A W : Type} [DecidableEq A] (m : NetworkTrafficBudget A W) (a w), ¬ m.inducible a w → ¬ InsufficientControlOfNetworkMessageVolume m a w
) :=
fun _ _ _ blocked bad => blocked bad.1

theorem case_406_to_405 : (
open CWE CWE.NetworkTrafficBudget in
∀ {A W : Type} [DecidableEq A] {m : NetworkTrafficBudget A W} {a w} (work : NetworkTransmission A → Nat) {gate : Prop}, InsufficientControlOfNetworkMessageVolume m a w → ((m.transmissions a w).map work).sum < m.volume a w → ¬ gate → AsymmetricResourceConsumption (m.exchange a w work gate)
) :=
CWE.NetworkTrafficBudget.to_405

theorem case_406_covered_work : (
open CWE CWE.NetworkTrafficBudget in
InsufficientControlOfNetworkMessageVolume exampleWindow true () ∧ ¬ AsymmetricResourceConsumption (exampleWindow.exchange true () NetworkTransmission.amount False)
) :=
CWE.NetworkTrafficBudget.covered_work

theorem case_406_processor_work : (
open CWE CWE.NetworkTrafficBudget in
AsymmetricResourceConsumption (ResourceExchange.metered (false,()) ⟨(),.consumed,2⟩ 1 0 True False) ∧ ¬ InsufficientControlOfNetworkMessageVolume exampleWindow false ()
) :=
⟨(CWE.ResourceExchange.metered_iff (false,()) ⟨(),.consumed,2⟩ 1 0 True False).mpr ⟨trivial, by decide, by decide, id⟩, CWE.NetworkTrafficBudget.other_actor_within⟩

end VulnologyTests.Proofs.NetworkMessageVolume
