import Vulnology.CWE.SqlQueryOperations
import Vulnology.CWE.CWE1176InefficientCpuComputation

namespace CWE.SQLQuery

theorem Operations.inefficient_iff {q : Operations T} {p : OperationThresholds}
    (large : ExcessiveQueryOperationsOnLargeTable q p) (available suitable : Bool) (actual alternative : Nat) :
    InefficientCPUComputation (CPUComputation.comparison q.performed available suitable actual alternative) () false ↔
      available = true ∧ suitable = true ∧ alternative < actual := by
  rw [CPUComputation.comparison_iff]
  simp [large.1]

end CWE.SQLQuery
