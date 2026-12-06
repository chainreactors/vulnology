import Vulnology.CWE.SqlQueryOperationEfficiency

namespace VulnologyTests.Proofs.SqlQueryOperationEfficiency

theorem case_1049_same_workload_comparison : (
open CWE CWE.SQLQuery in ∀ {T : Type} {q : Operations T} {p}, ExcessiveQueryOperationsOnLargeTable q p → ∀ available suitable actual alternative, InefficientCPUComputation (CPUComputation.comparison q.performed available suitable actual alternative) () false ↔ available = true ∧ suitable = true ∧ alternative < actual
) :=
@CWE.SQLQuery.Operations.inefficient_iff

theorem case_1049_cpu_tie : (
open CWE CWE.SQLQuery in ExcessiveQueryOperationsOnLargeTable (⟨true, [(0, 4)], 2, 2⟩ : Operations Nat) ⟨4, 2, 2, .both⟩ ∧ ¬ InefficientCPUComputation (CPUComputation.comparison true true true 5 5) () false
) :=
⟨by decide, fun h => (Nat.lt_irrefl 5) ((CWE.CPUComputation.comparison_iff ..).mp h).2.2.2⟩

end VulnologyTests.Proofs.SqlQueryOperationEfficiency
