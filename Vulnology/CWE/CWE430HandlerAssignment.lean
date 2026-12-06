import Vulnology.CWE.HandlerProvision

namespace CWE

/-- Optional handlers may still be subject to an assignment policy.
Applicability and allowed handlers come from the deployment contract. -/
structure HandlerAssignment (Component Case Handler : Type) extends HandlerProvision Component Case Handler where
  specified : Component → Case → Prop
  permits : Component → Case → Handler → Prop

def WrongHandlerAt (m : HandlerAssignment C E H) (c : C) (event : E) : Prop :=
  m.boundary.inScope c ∧ m.boundary.possible c event ∧ m.specified c event ∧
    ∃ h, m.available c event = some (some h) ∧ ¬ m.permits c event h

def DeploymentOfWrongHandler (m : HandlerAssignment C E H) (c : C) : Prop :=
  ∃ event, WrongHandlerAt m c event

theorem permitted_assignments_exclude_wrong_handler {m : HandlerAssignment C E H} {c}
    (permitted : ∀ e h, m.boundary.possible c e → m.specified c e →
      m.available c e = some (some h) → m.permits c e h) : ¬ DeploymentOfWrongHandler m c := by
  rintro ⟨e, _, possible, specified, h, selected, wrong⟩
  exact wrong (permitted e h possible specified selected)

end CWE
