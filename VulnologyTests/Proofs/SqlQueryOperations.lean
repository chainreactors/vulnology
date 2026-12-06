import Vulnology.CWE.SqlQueryOperations

namespace VulnologyTests.Proofs.SqlQueryOperations

theorem case_1049_unexecuted : (
open CWE CWE.SQLQuery in ¬ ExcessiveQueryOperationsOnLargeTable (⟨false, [(0, 12)], 2, 3⟩ : Operations Nat) ⟨12, 2, 3, .both⟩
) :=
by decide

theorem case_1049_no_large_target : (
open CWE CWE.SQLQuery in ¬ ExcessiveQueryOperationsOnLargeTable (⟨true, [(0, 7), (1, 8)], 3, 3⟩ : Operations Nat) ⟨12, 2, 3, .both⟩
) :=
by decide

end VulnologyTests.Proofs.SqlQueryOperations
