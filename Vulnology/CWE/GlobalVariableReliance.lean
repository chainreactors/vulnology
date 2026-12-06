import Vulnology.Theories.Material

namespace CWE.GlobalReliance

inductive Mode where
  | read | write | readWrite
  deriving DecidableEq, Lean.FromJson

/-- One statically resolved occurrence of a read or write of a global binding. -/
structure Access (Binding Point Region : Type) where
  binding : Binding
  point : Point
  region : Region
  mode : Mode
  deriving DecidableEq

/-- For each binding the reviewer identifies the complete set of narrower
storage contexts in which its information can be preserved across its uses. -/
structure Model (Binding Point Region Context : Type) where
  accesses : List (Access Binding Point Region)
  alternatives : Binding → List Context

def Model.avoidable (m : Model B P R C) : List (Access B P R) :=
  m.accesses.filter (fun a => !(m.alternatives a.binding).isEmpty)

end CWE.GlobalReliance

namespace CWE

/-- The reviewed metric and maximum belong to the same code scope. A
statement can both read and write one binding at a single source point. -/
def ExcessiveRelianceOnGlobalVariables (m : GlobalReliance.Model B P R C)
    (measure : List (GlobalReliance.Access B P R) → Nat) (maximum : Nat) : Prop :=
  m.avoidable.isEmpty = false ∧ maximum < measure m.avoidable

instance (m : GlobalReliance.Model B P R C) (measure) (maximum) :
    Decidable (ExcessiveRelianceOnGlobalVariables m measure maximum) := by
  unfold ExcessiveRelianceOnGlobalVariables
  infer_instance

namespace GlobalReliance

theorem no_narrower_context (m : Model B P R C) (measure maximum)
    (needed : ∀ a ∈ m.accesses, m.alternatives a.binding = []) :
    ¬ ExcessiveRelianceOnGlobalVariables m measure maximum := by
  have empty : m.avoidable = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a h
    simp [needed a h]
  intro excessive
  simpa [empty] using excessive.1

theorem at_limit (m : Model B P R C) (measure : List (Access B P R) → Nat) :
    ¬ ExcessiveRelianceOnGlobalVariables m measure (measure m.avoidable) :=
  fun excessive => (Nat.lt_irrefl _) excessive.2

end GlobalReliance
end CWE
