import Vulnology.Theories.Material

namespace CWE.SQLQuery

/-- One physical access to a base table, possibly through a logical SQL view.
The two row counts refer to the same table and execution. -/
inductive Path where
  | tableTraversal | otherUnindexed | indexPoint | indexRange | indexTraversal
  deriving DecidableEq

structure Access where
  path : Path
  tableRows : Nat
  visitedRows : Nat
  deriving DecidableEq

structure RangeThresholds where
  minimumTableRows : Nat
  minimumRangeRows : Nat
  deriving Lean.FromJson

abbrev Access.sequential (a : Access) : Prop := a.path = .tableTraversal

abbrev Access.wideRange (a : Access) (p : RangeThresholds) : Prop :=
  a.path = .indexRange ∧ p.minimumTableRows ≤ a.tableRows ∧ p.minimumRangeRows ≤ a.visitedRows

/-- The host chooses the configuration, SQL text and bindings. A replay fixes
one physical access. Other configurations may permit multiple accesses. -/
def Access.replay (a : Access) : Access → Prop := fun candidate => candidate = a

end CWE.SQLQuery

namespace CWE

/-- An SQL table or view query can perform a sequential search of the table
without using an index in the selected configuration. -/
def SequentialSearchWithoutIndex (permitted : SQLQuery.Access → Prop) : Prop :=
  ∃ a, permitted a ∧ a.sequential

/-- One permitted index range can cover the approved number of rows of the
same large table. Both policy minima are inclusive. -/
def ExcessiveIndexRangeScan (permitted : SQLQuery.Access → Prop) (policy : SQLQuery.RangeThresholds) : Prop :=
  ∃ a, permitted a ∧ a.wideRange policy

namespace SQLQuery

theorem replay_sequential_iff (a : Access) :
    SequentialSearchWithoutIndex a.replay ↔ a.sequential := by
  simp [SequentialSearchWithoutIndex, Access.replay]

theorem replay_range_iff (a : Access) (p : RangeThresholds) :
    ExcessiveIndexRangeScan a.replay p ↔ a.wideRange p := by
  simp [ExcessiveIndexRangeScan, Access.replay]

end SQLQuery
end CWE
