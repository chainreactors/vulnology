import Vulnology.CWE.CWE911ReferenceCountUpdate

namespace CWE.ReferenceCounting

/-- One known accounting boundary. Both identities denote lifetime instances.
`occurred` includes completion of that boundary even if a required write was
omitted. Values and approved count are independently known; absent evidence
must not be represented by zero, false, or an invented completed operation.

This projects an observation; it neither interprets a heap nor creates a
reference, release or subsequent use. -/
structure Observation (Resource : Type) where
  resource : Resource
  accountedResource : Resource
  before : Int
  after : Int
  intended : Int
  managed : Bool
  inScope : Bool
  occurred : Bool

variable {Resource : Type}

def Observation.model (o : Observation Resource) :
    ReferenceCounting Bool Unit Resource where
  protocol := {
    step := fun before _ after => before = false ∧ after = true ∧ o.occurred = true
    inScope := fun _ resource => resource = o.resource ∧ o.inScope = true
    controlled := fun state _ => state = false ∨ o.after = o.intended }
  initial := false
  manages := fun _ resource => resource = o.resource ∧ o.managed = true
  accountsFor := fun _ _ _ resource => resource = o.accountedResource
  count := fun state _ => if state then o.after else o.before
  approved := fun _ _ _ count => count = o.intended

theorem Observation.incorrect_iff (o : Observation Resource) :
    ImproperReferenceCountUpdate o.model ↔
      o.occurred = true ∧ o.managed = true ∧ o.inScope = true ∧
      o.resource = o.accountedResource ∧ o.after ≠ o.intended := by
  constructor
  · rintro ⟨_, before, _, after, resource, _, ⟨rfl, rfl, occurred⟩,
      ⟨rfl, managed⟩, same, ⟨_, scope⟩, wrong⟩
    exact ⟨occurred, managed, scope, same, wrong⟩
  · rintro ⟨occurred, managed, scope, same, wrong⟩
    exact ⟨[], false, (), true, o.resource, .nil _, ⟨rfl, rfl, occurred⟩,
      ⟨rfl, managed⟩, same, ⟨rfl, scope⟩, wrong⟩

def Observation.violated [DecidableEq Resource] (o : Observation Resource) : Bool :=
  decide (o.occurred = true ∧ o.managed = true ∧ o.inScope = true ∧
    o.resource = o.accountedResource ∧ o.after ≠ o.intended)

theorem Observation.violated_iff [DecidableEq Resource] (o : Observation Resource) :
    o.violated = true ↔ ImproperReferenceCountUpdate o.model := by
  rw [o.incorrect_iff]
  simp only [violated, decide_eq_true_eq]

theorem Observation.incorrect_implies_resourceControl
    {o : Observation Resource} (wrong : ImproperReferenceCountUpdate o.model) :
    ImproperResourceControl o.model.protocol o.model.initial := by
  apply referenceCountUpdate_implies_resourceControl (m := o.model) _ wrong
  rintro before event after resource ⟨rfl, rfl, _⟩ ⟨_, _, _, incorrect⟩
    (impossible | correct)
  · cases impossible
  · exact incorrect correct

end CWE.ReferenceCounting
