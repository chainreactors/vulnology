import Vulnology.CWE.BoxedOperation

namespace CWE.Boxing

/-- A closed comparison of two feasible primitive identity implementations under
the same cost measure. The false index selects the method under review. -/
structure Comparison where
  critical : Bool
  usesBoxed : Bool
  currentCost : Nat
  alternativeCost : Nat

def Comparison.model (c : Comparison) : BoxedOperation Bool Unit where
  critical a := a = false ∧ c.critical = true
  usesBoxed a := a = false ∧ c.usesBoxed = true
  feasible _ _ := True
  alternative _ a b := a = false ∧ b = true
  cost _ a := if a then c.alternativeCost else c.currentCost

def Comparison.meaning (c : Comparison) := IncorrectUseOfBoxingForPerformanceCriticalOperations c.model false
def Comparison.test (c : Comparison) := c.critical && c.usesBoxed && decide (c.alternativeCost < c.currentCost)

theorem Comparison.correct (c : Comparison) : c.test = true ↔ c.meaning := by
  simp [test, meaning, IncorrectUseOfBoxingForPerformanceCriticalOperations, BoxedOperation.Saving, model, and_assoc]

end CWE.Boxing
