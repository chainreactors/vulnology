import Vulnology.CWE.DataOriginItems

namespace CWE
open DataOrigin

/-- All members belong to the same selected structure at the assessed boundary.
The supplied policy classifies each item in this context. -/
def TrustBoundaryViolation {F O : Type} (trusted : Item F O → Bool) (members : List (Item F O)) : Prop :=
  (∃ x ∈ members, trusted x = true) ∧ (∃ x ∈ members, trusted x = false)

instance {F O : Type} [DecidableEq F] [DecidableEq O] (trusted : Item F O → Bool) (members : List (Item F O)) :
    Decidable (TrustBoundaryViolation trusted members) := by unfold TrustBoundaryViolation; infer_instance

end CWE
