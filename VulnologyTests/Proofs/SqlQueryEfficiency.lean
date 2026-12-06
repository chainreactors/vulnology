import Vulnology.CWE.SqlQueryEfficiency

namespace VulnologyTests.Proofs.SqlQueryEfficiency

theorem case_1067_comparable_cpu : (
open CWE CWE.SQLQuery in ∀ {p : Access → Prop} {A : Type} (cpu : CPUComputation Access A) (current indexed : A), SequentialSearchWithoutIndex p → (∀ a, p a → a.sequential → cpu.performed a current) → (∀ a, cpu.performed a current → cpu.available a indexed) → (∀ a, cpu.performed a current → cpu.meetsNeeds a indexed) → (∀ a, cpu.performed a current → a.sequential → cpu.cpuWork a indexed < cpu.cpuWork a current) → ∃ a, p a ∧ a.sequential ∧ InefficientCPUComputation cpu a current
) :=
@CWE.SQLQuery.sequential_implies_inefficient

theorem case_1067_equal_cpu : (
open CWE CWE.SQLQuery in ∀ rows, SequentialSearchWithoutIndex (Access.replay ⟨.tableTraversal, rows, rows⟩) ∧ ¬ InefficientCPUComputation (CPUComputation.comparison true true true rows rows) () false
) :=
CWE.SQLQuery.equal_cost_boundary

end VulnologyTests.Proofs.SqlQueryEfficiency
