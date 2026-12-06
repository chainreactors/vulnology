import Vulnology.CWE.MixedTrustResource

namespace VulnologyTests.Proofs.MixedTrustResource

theorem case_501_reached_control_invariant : (
open CWE CWE.DataOrigin in ∀ {F O S E R : Type} (trusted : Item F O → Bool) (members : List (Item F O))
    (p : ResourceProtocol S E R) (initial here : S) (trace : List E) (structureId : R)
    (_executed : TransitionSystem.Runs p.step initial trace here) (_scope : p.inScope here structureId)
    (_separated : p.controlled here structureId → ∀ x ∈ members, ∀ y ∈ members, trusted x = trusted y)
    (_mixed : TrustBoundaryViolation trusted members), ImproperResourceControl p initial
) :=
@CWE.MixedTrust.loss_of_separation

theorem case_501_independent_resource_control : (
open CWE CWE.DataOrigin in ∃ (members : List (Item Nat Bool)) (p : ResourceProtocol Unit Unit Unit),
      TrustBoundaryViolation (·.origin) members ∧ ¬ ImproperResourceControl p ()
) :=
@CWE.MixedTrust.other_control

end VulnologyTests.Proofs.MixedTrustResource
