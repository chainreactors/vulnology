import Vulnology.CWE.StorageOperations

namespace CWE.StorageMethods

/-- The approved protocol fixes the applicable operation identities.
Implemented pairs bind each supplied operation to the actual method declaration. -/
structure Evidence where
  element : Nat
  eligible : Bool
  operations : List Nat
  implementations : List (Nat × Nat)

def Evidence.family (e : Evidence) : AssociatedOperations Nat Nat Nat where
  selected element operation := element = e.element ∧ operation ∈ e.operations
  provides element operation method := element = e.element ∧ (operation, method) ∈ e.implementations

def Evidence.supports (e : Evidence) (op : Nat) := e.implementations.any (fun pair => pair.1 == op)

theorem Evidence.supports_iff (e : Evidence) (op : Nat) :
    e.supports op = true ↔ e.family.available e.element op := by
  simp [supports, AssociatedOperations.available, family, List.any_eq_true]

inductive Rule where | serialization | comparison
  deriving DecidableEq

def Rule.meaning (r : Rule) (e : Evidence) : Prop := match r with
  | .serialization => MissingSerializationMethod e.family (· = e.element) (fun _ => e.eligible = true) e.element
  | .comparison => MissingStorableComparison e.family (· = e.element) (fun _ => e.eligible = true) e.element

def Rule.missing (r : Rule) (e : Evidence) : List Nat := match r with
  | .serialization => if e.operations.any e.supports then [] else [e.element]
  | .comparison => e.operations.filter (fun op => !e.supports op)

def Rule.test (r : Rule) (e : Evidence) : Bool := e.eligible && !(r.missing e).isEmpty

theorem Rule.correct (r : Rule) (e : Evidence) : r.test e = true ↔ r.meaning e := by
  have avail (op) := (e.supports_iff op).symm
  have selected (op) : e.family.selected e.element op ↔ op ∈ e.operations := by simp [Evidence.family]
  cases r with
  | serialization =>
    simp [test, meaning, missing, MissingSerializationMethod, selected, avail,
      List.any_eq_true]
  | comparison =>
    simp [test, meaning, missing, MissingStorableComparison, selected, avail,
      List.filter_eq_nil_iff]


theorem partial_method_set :
    ∃ e, ¬ Rule.serialization.meaning e ∧ Rule.comparison.meaning e := by
  let e : Evidence := ⟨0, true, [1, 2], [(1, 3)]⟩
  exact ⟨e, fun h => Bool.noConfusion ((Rule.serialization.correct e).mpr h),
    (Rule.comparison.correct e).mp rfl⟩

end CWE.StorageMethods
