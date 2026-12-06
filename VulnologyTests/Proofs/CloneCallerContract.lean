import Vulnology.CWE.CloneCallerContract

namespace VulnologyTests.Proofs.CloneCallerContract

theorem case_580_required_contract : (
open CWE in ∀ {S : Type} (m : CloneBody S) (required : CallerSpecification.Origin → Prop), ImproperFollowingOfSpecificationByCaller (m.contract required) () ↔ (∃ a, required a) ∧ CloneMethodWithoutSuperClone m
) :=
@CWE.CloneBody.required_iff

theorem case_580_without_requirement : (
open CWE in ∃ m : CloneBody Nat, CloneMethodWithoutSuperClone m ∧ ¬ ImproperFollowingOfSpecificationByCaller (m.contract (fun _ => False)) ()
) :=
CWE.CloneBody.without_requirement

end VulnologyTests.Proofs.CloneCallerContract
