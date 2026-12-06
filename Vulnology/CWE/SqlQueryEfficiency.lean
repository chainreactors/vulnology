import Vulnology.CWE.SqlQueryAccess
import Vulnology.CWE.CWE1176InefficientCpuComputation

namespace CWE.SQLQuery

/-- The queried configuration permits the access. Independent observations
establish its execution and compare a suitable alternative on that workload. -/
theorem sequential_implies_inefficient {permitted : Access → Prop} {Algorithm : Type}
    (cpu : CPUComputation Access Algorithm) (current indexed : Algorithm)
    (sequential : SequentialSearchWithoutIndex permitted)
    (ran : ∀ a, permitted a → a.path = .tableTraversal → cpu.performed a current)
    (available : ∀ a, cpu.performed a current → cpu.available a indexed)
    (suitable : ∀ a, cpu.performed a current → cpu.meetsNeeds a indexed)
    (cheaper : ∀ a, cpu.performed a current → a.path = .tableTraversal →
      cpu.cpuWork a indexed < cpu.cpuWork a current) :
    ∃ a, permitted a ∧ a.path = .tableTraversal ∧ InefficientCPUComputation cpu a current := by
  obtain ⟨a, member, scan⟩ := sequential
  have actual := ran a member scan
  exact ⟨a, member, scan, actual, indexed, available a actual, suitable a actual, cheaper a actual scan⟩

theorem equal_cost_boundary (rows : Nat) :
    SequentialSearchWithoutIndex (Access.replay ⟨.tableTraversal, rows, rows⟩) ∧
    ¬ InefficientCPUComputation (CPUComputation.comparison true true true rows rows) () false := by
  exact ⟨(replay_sequential_iff _).mpr rfl, fun h => (Nat.lt_irrefl rows)
    ((CPUComputation.comparison_iff ..).mp h).2.2.2⟩

end CWE.SQLQuery
