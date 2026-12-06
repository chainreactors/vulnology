import Vulnology.CWE.FloatingComparisonParents

namespace CWE.FloatingComparisonExamples

def equalPair (p : Nat × Nat) := p.1 == p.2

/-- The recorded call returns true correctly. Another feasible rounding at
the same site changes an equal pair into an unequal pair. -/
def site : FloatingComparison Unit Nat Unit :=
  { FloatingComparison.observed (5,5) (5,5) equalPair true True with
    represents := fun _ ideal actual => (ideal = (4,4) ∧ actual = (3,4)) ∨
      (ideal = (5,5) ∧ actual = (5,5)) }

theorem susceptible : FloatingPointComparisonWithIncorrectOperator site () :=
  ⟨trivial,(),trivial,⟨trivial,trivial,rfl⟩,(4,4),(3,4),Or.inl ⟨rfl,rfl⟩,rfl,Bool.false_ne_true⟩

theorem nonfloating_operands : ¬ FloatingPointComparisonWithIncorrectOperator
    { site with bothFloating := fun _ => False } () := fun h => h.1

theorem correct_call : FloatingPointComparisonWithIncorrectOperator site () ∧ ¬ IncorrectComparison site.comparison () := by
  refine ⟨susceptible, completeComparisons_exclude_incorrectComparison ?_⟩
  rintro b ⟨_,_,ret⟩
  exact (Option.some.inj ret).symm

def deliberate : OperatorLogic Unit Unit (Nat × Nat) Bool where
  inScope _ := True
  applied _ _ p r := r = equalPair p
  intended _ _ _ := True
  intentUnique _ _ _ _ _ _ := rfl
  role _ := .comparison
  accidental _ := False
  securityRelevant _ := True
  changesLogic _ _ _ _ := False

theorem deliberate_choice : FloatingPointComparisonWithIncorrectOperator site () ∧ ¬ IncorrectOperator deliberate () :=
  ⟨susceptible,fun h => h.2.1⟩

theorem ordering_can_change :
    FloatingPointComparisonWithIncorrectOperator
      (FloatingComparison.observed (1,2) (2,2) (fun p : Nat × Nat => decide (p.1 < p.2)) true False) () :=
  (FloatingComparison.observed_iff ..).2 ⟨rfl,by decide⟩

end CWE.FloatingComparisonExamples
