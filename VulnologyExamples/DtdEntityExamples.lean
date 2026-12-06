import Vulnology.CWE.DtdEntityParents

namespace CWE.DtdEntityExamples

/-- One admitted plan, with an independently approved nesting allowance. -/
def counted (count allowance : Nat) : DtdAdmission Unit Unit where
  usesXML _ := True
  permitsDTD _ := True
  admits _ _ := True
  nestedCount _ n := n = count
  within _ _ n := n ≤ allowance

theorem counted_iff (count allowance : Nat) :
    ImproperRestrictionOfRecursiveEntityReferences (counted count allowance) () ↔ allowance < count := by
  constructor
  · rintro ⟨_,_,_,_,_,rfl,_,over⟩
    exact Nat.lt_of_not_ge over
  · intro over
    exact ⟨trivial,trivial,(),count,trivial,rfl,Nat.zero_lt_of_lt over,Nat.not_le_of_lt over⟩

abbrev site := counted 1 0

theorem uncontrolled : ImproperRestrictionOfRecursiveEntityReferences site () :=
  (counted_iff 1 0).mpr (by decide)

def idle : RecursionConsumption (Unit × Unit) Unit Unit where
  inScope _ := True
  initial _ := ()
  step _ _ _ _ := False
  recursiveAllocation _ _ _ _ _ := False
  consumed _ := 0
  allowance _ := 0

theorem before_allocation :
    ImproperRestrictionOfRecursiveEntityReferences site () ∧ ¬ UncontrolledRecursion idle ((),()) :=
  ⟨uncontrolled, absentRecursiveAllocations_exclude_excess (fun _ _ _ _ => id)⟩

theorem internal_only :
    ImproperRestrictionOfRecursiveEntityReferences site () ∧ ¬ AsymmetricResourceConsumption
      (ResourceExchange.metered ((),()) ⟨(), .consumed, 3⟩ 0 0 False False) := by
  refine ⟨uncontrolled, ?_⟩
  rw [ResourceExchange.metered_iff]
  simp

end CWE.DtdEntityExamples
