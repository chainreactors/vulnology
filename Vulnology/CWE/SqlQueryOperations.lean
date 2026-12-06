namespace CWE.SQLQuery

structure Operations (Table : Type) where
  performed : Bool
  tableSizes : List (Table × Nat)
  joins : Nat
  subqueries : Nat

/-- The description counts both kinds. The terminology note also allows a
project to define a large number of joins or subqueries independently. -/
inductive CountingPolicy where
  | both | either
  deriving DecidableEq

structure OperationThresholds where
  minimumTableRows : Nat
  minimumJoins : Nat
  minimumSubqueries : Nat
  counting : CountingPolicy

def OperationThresholds.complex (p : OperationThresholds) (q : Operations T) : Prop :=
  match p.counting with
  | .both => p.minimumJoins ≤ q.joins ∧ p.minimumSubqueries ≤ q.subqueries
  | .either => p.minimumJoins ≤ q.joins ∨ p.minimumSubqueries ≤ q.subqueries

instance (p : OperationThresholds) (q : Operations T) : Decidable (p.complex q) := by
  unfold OperationThresholds.complex
  cases p.counting <;> infer_instance

end CWE.SQLQuery

namespace CWE

def ExcessiveQueryOperationsOnLargeTable (q : SQLQuery.Operations T) (p : SQLQuery.OperationThresholds) : Prop :=
  q.performed = true ∧ (∃ t ∈ q.tableSizes, p.minimumTableRows ≤ t.2) ∧ p.complex q

instance (q : SQLQuery.Operations T) (p : SQLQuery.OperationThresholds) :
    Decidable (ExcessiveQueryOperationsOnLargeTable q p) := by
  unfold ExcessiveQueryOperationsOnLargeTable
  infer_instance

end CWE
