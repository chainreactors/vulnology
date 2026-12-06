namespace CWE.TableIndices

structure Snapshot (Index : Type) where
  used : Bool
  observedRows : Option Nat
  indices : List Index

structure ApprovedThresholds where
  minimumLargeRows : Nat
  maximumIndices : Nat

def Snapshot.Complete {Index : Type} (snapshot : Snapshot Index) : Prop :=
  snapshot.observedRows.isSome = true ∧ snapshot.indices.Nodup

instance {Index : Type} [DecidableEq Index] (snapshot : Snapshot Index) : Decidable snapshot.Complete := by
  unfold Snapshot.Complete
  infer_instance

end CWE.TableIndices

namespace CWE

/-- Both thresholds apply to the same table in use and the same snapshot:
large starts at the approved minimum and excess is strictly above the maximum. -/
def LargeDataTableWithExcessiveIndices {Index : Type} (snapshot : TableIndices.Snapshot Index)
    (approved : TableIndices.ApprovedThresholds) : Prop :=
  snapshot.used = true ∧ ∃ rows ∈ snapshot.observedRows,
    approved.minimumLargeRows ≤ rows ∧ approved.maximumIndices < snapshot.indices.length

instance {Index : Type} (snapshot : TableIndices.Snapshot Index) (approved : TableIndices.ApprovedThresholds) :
    Decidable (LargeDataTableWithExcessiveIndices snapshot approved) := by
  unfold LargeDataTableWithExcessiveIndices
  infer_instance

end CWE
