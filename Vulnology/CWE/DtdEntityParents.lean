import Vulnology.CWE.DtdEntityRestriction
import Vulnology.CWE.ResourceAmplification
import Vulnology.CWE.IterationModel

namespace CWE.DtdAdmission

/-- A DTD allowance describes possible definitions. To transfer to CWE-674
one must additionally identify a reached recursive allocation and excess
consumption during processing of the same admitted plan. -/
theorem to_recursion {S P State E : Type} {m : DtdAdmission S P} {s : S} {r : RecursionConsumption (S × P) State E}
    (scope : ∀ p, m.admits s p → r.inScope (s,p))
    (allocation : ∀ p n, m.uncontrolled s p n → ∃ history before e after amount,
      TransitionSystem.Runs (r.step (s,p)) (r.initial (s,p)) history before ∧ r.step (s,p) before e after ∧
      r.recursiveAllocation (s,p) before e after amount ∧ 0 < amount ∧
      r.consumed after = r.consumed before + amount ∧ r.allowance (s,p) < r.consumed after)
    (h : ImproperRestrictionOfRecursiveEntityReferences m s) :
    ∃ p, m.admits s p ∧ UncontrolledRecursion r (s,p) := by
  obtain ⟨_,_,p,n,bad⟩ := h
  exact ⟨p,bad.1,scope p bad.1,allocation p n bad⟩

/-- Nested reference counts and charged resource quantities have distinct units. -/
theorem to_exchange {m : DtdAdmission S P} {s : S} {x : ResourceExchange (S × P) R W}
    (charge : P → ResourceImpact R)
    (effect : ∀ p n, m.uncontrolled s p n → x.unbalanced (s,p) (charge p))
    (h : ImproperRestrictionOfRecursiveEntityReferences m s) : AsymmetricResourceConsumption x := by
  obtain ⟨_,_,p,n,bad⟩ := h
  exact ⟨(s,p),charge p,effect p n bad⟩

end CWE.DtdAdmission
