import Vulnology.CWE.FinalizerSuperContract

namespace VulnologyTests.Proofs.FinalizerSuperContract

theorem case_568_to_573 : (
open CWE in ∀ (d : FinalizerDelegation Nat) (binding : CallerSpecification.Origin → Prop), ImproperFollowingOfSpecificationByCaller (d.contract binding) () ↔ FinalizerWithoutSuperFinalize d ∧ ∃ origin, binding origin
) :=
CWE.FinalizerDelegation.contract_iff

theorem case_568_no_contract : (
open CWE in ∃ d : FinalizerDelegation Nat, FinalizerWithoutSuperFinalize d ∧ ¬ ImproperFollowingOfSpecificationByCaller (d.contract (fun _ => False)) ()
) :=
⟨⟨true,[]⟩, ⟨rfl,rfl⟩, CWE.FinalizerDelegation.no_contract _⟩

end VulnologyTests.Proofs.FinalizerSuperContract
