import Vulnology.CWE.SqlQueryAccess

namespace VulnologyTests.Proofs.SqlQueryAccess

theorem case_1067_possible_scan : (
open CWE CWE.SQLQuery in ∀ (a : Access), SequentialSearchWithoutIndex a.replay ↔ a.sequential
) :=
CWE.SQLQuery.replay_sequential_iff

theorem case_1067_unindexed_nonsearch : (
open CWE CWE.SQLQuery in ¬ SequentialSearchWithoutIndex (Access.replay ⟨.otherUnindexed, 8, 0⟩)
) :=
fun h => (by decide : ¬ (CWE.SQLQuery.Access.mk .otherUnindexed 8 0).sequential) ((CWE.SQLQuery.replay_sequential_iff _).mp h)

theorem case_1094_one_range : (
open CWE CWE.SQLQuery in ∀ (a : Access) (p : RangeThresholds), ExcessiveIndexRangeScan a.replay p ↔ a.wideRange p
) :=
CWE.SQLQuery.replay_range_iff

theorem case_1094_same_execution : (
open CWE CWE.SQLQuery in ¬ ExcessiveIndexRangeScan (fun a : Access => a = ⟨.indexRange, 4, 4⟩ ∨ a = ⟨.indexRange, 8, 2⟩) ⟨8, 4⟩
) :=
by intro ⟨a, h, wide⟩; rcases h with rfl | rfl <;> revert wide <;> decide

end VulnologyTests.Proofs.SqlQueryAccess
