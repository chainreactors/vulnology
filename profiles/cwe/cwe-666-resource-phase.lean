namespace CWE

/-- The resource identifies one lifetime. The phase at the operation and the
policy for that operation are independent of the fact that it ran. -/
structure ResourcePhasePolicy (Resource : Type u) (Moment : Type v) (Operation : Type w) (Phase : Type z) where
  inScope : Resource → Moment → Prop
  performed : Resource → Moment → Operation → Prop
  phaseAt : Resource → Moment → Phase
  permits : Resource → Operation → Phase → Prop

variable {Resource : Type u} {Moment : Type v} {Operation : Type w} {Phase : Type z}

/-- CWE-666. The product performed an operation in a phase outside the
independently permitted phases for the operation on this resource. -/
def OperationInWrongPhase (p : ResourcePhasePolicy Resource Moment Operation Phase)
    (resource : Resource) (moment : Moment) : Prop :=
  p.inScope resource moment ∧ ∃ op, p.performed resource moment op ∧
    ¬ p.permits resource op (p.phaseAt resource moment)

/-- Restrict attention to a particular operation whose forbidden phase is
characterized by a proposition, for example a prior invalidation. -/
def ResourcePhasePolicy.single (scope performed forbidden : Resource → Moment → Prop) :
    ResourcePhasePolicy Resource Moment Unit Prop where
  inScope := scope
  performed r t _ := performed r t
  phaseAt := forbidden
  permits _ _ phase := ¬ phase

theorem ResourcePhasePolicy.single_wrongPhase_iff (scope performed forbidden : Resource → Moment → Prop)
    (r : Resource) (t : Moment) :
    OperationInWrongPhase (single scope performed forbidden) r t ↔
      scope r t ∧ performed r t ∧ forbidden r t := by
  constructor
  · rintro ⟨inScope, _, actual, wrong⟩
    exact ⟨inScope, actual, Classical.byContradiction wrong⟩
  · rintro ⟨inScope, actual, disallowed⟩
    exact ⟨inScope, (), actual, fun allowed => allowed disallowed⟩

end CWE
