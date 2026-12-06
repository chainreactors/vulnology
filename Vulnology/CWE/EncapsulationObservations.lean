import Vulnology.CWE.EncapsulationBoundary

namespace CWE.Encapsulation

def Boundary.observed {R D M C : Type} (records : List R) (detail : R → Option (Detail D M))
    (client : R → C) (policy : Detail D M → C → Prop) : Boundary D M C where
  mustHide := policy
  exposed d c := ∃ r ∈ records, detail r = some d ∧ client r = c

theorem Boundary.permitted_observations {R D M C : Type} {records : List R} {detail : R → Option (Detail D M)}
    {client : R → C} {policy : Detail D M → C → Prop}
    (permitted : ∀ r ∈ records, ∀ d, detail r = some d → ¬ policy d (client r)) :
    ¬ InsufficientEncapsulation (Boundary.observed records detail client policy) := by
  rintro ⟨d, _, prohibited, r, member, identified, rfl⟩
  exact permitted r member d identified prohibited

end CWE.Encapsulation
