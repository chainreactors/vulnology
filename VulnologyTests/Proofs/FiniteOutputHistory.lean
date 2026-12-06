import Vulnology.CWE.FiniteOutputHistory

namespace VulnologyTests.Proofs.FiniteOutputHistory

theorem case_343_compatible_executions : (
open CWE CWE.OutputHistory in ∀ {V : Type} [DecidableEq V] (t : Table V) (h : List V) (v : V), 0 < FiniteRandomness.mass v (t.tickets h) ↔ (h,v) ∈ t.rows
) :=
@CWE.OutputHistory.Table.positive_iff

end VulnologyTests.Proofs.FiniteOutputHistory
