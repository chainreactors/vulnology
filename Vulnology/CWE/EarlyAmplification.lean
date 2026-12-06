import Vulnology.Theories.EventOrder

namespace CWE

/-- Each invocation identifies the entity and the requested operation.
The occurrence may belong to any feasible execution, even if the deployment
has no log of it. Clearance is successful authentication or authorization
applicable to that entity and still valid for that particular action. -/
structure OperationAdmission (Invocation Moment : Type) where
  performed : Invocation → Moment → Prop
  legitimate : Invocation → Prop
  expensive : Invocation → Moment → Prop
  clearance : Invocation → Moment → Moment → Prop
  order : Invocation → EventOrder.Strict Moment

def OperationAdmission.clearedBefore (m : OperationAdmission I T) (i : I) (t : T) : Prop :=
  ∃ check, m.clearance i t check ∧ (m.order i).before check t

def OperationAdmission.earlyAt (m : OperationAdmission I T) (i : I) (t : T) : Prop :=
  m.performed i t ∧ m.legitimate i ∧ m.expensive i t ∧ ¬ m.clearedBefore i t

def EarlyAmplification (m : OperationAdmission I T) : Prop :=
  ∃ i t, m.earlyAt i t

theorem OperationAdmission.guarded {m : OperationAdmission I T}
    (prior : ∀ i t, m.performed i t → m.legitimate i → m.expensive i t → m.clearedBefore i t) :
    ¬ EarlyAmplification m := by
  rintro ⟨i, t, used, valid, costly, absent⟩
  exact absent (prior i t used valid costly)

end CWE
