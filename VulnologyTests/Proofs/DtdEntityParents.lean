import Vulnology.CWE.DtdEntityParents

namespace VulnologyTests.Proofs.DtdEntityParents

theorem case_776_to_405_charged_plan : (
open CWE in ∀ {S P R W : Type} {m : DtdAdmission S P} {s : S} {x : ResourceExchange (S × P) R W} (charge : P → ResourceImpact R), (∀ p n, m.uncontrolled s p n → x.unbalanced (s,p) (charge p)) → ImproperRestrictionOfRecursiveEntityReferences m s → AsymmetricResourceConsumption x
) :=
fun charge effect bad => CWE.DtdAdmission.to_exchange charge effect bad

theorem case_776_to_674_recursive_allocation : (
open CWE in ∀ {S P State E : Type} {m : DtdAdmission S P} {s : S} {r : RecursionConsumption (S × P) State E}, (∀ p, m.admits s p → r.inScope (s,p)) → (∀ p n, m.uncontrolled s p n → ∃ history before e after amount, TransitionSystem.Runs (r.step (s,p)) (r.initial (s,p)) history before ∧ r.step (s,p) before e after ∧ r.recursiveAllocation (s,p) before e after amount ∧ 0 < amount ∧ r.consumed after = r.consumed before + amount ∧ r.allowance (s,p) < r.consumed after) → ImproperRestrictionOfRecursiveEntityReferences m s → ∃ p, m.admits s p ∧ UncontrolledRecursion r (s,p)
) :=
@CWE.DtdAdmission.to_recursion

end VulnologyTests.Proofs.DtdEntityParents
