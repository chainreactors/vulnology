namespace CWE

/-- A position identifies a unit of an indexable resource, for example an
element, byte offset or logical file record. `effective` includes operations
feasible through an index or pointer under the implementation's restrictions.
The independent boundary can vary by resource lifetime, state and operation. -/
structure IndexableResource (State : Type u) (Resource : Type v) (Operation : Type w) (Position : Type z) where
  inScope : State → Resource → Prop
  effective : State → Resource → Operation → Position → Prop
  within : State → Resource → Operation → Position → Prop

variable {State : Type u} {Resource : Type v} {Operation : Type w} {Position : Type z}

/-- CWE-118 (Class): effective indexed/pointer access can cross the intended
boundary of its own resource. A denied attempt gives no such witness. -/
def IncorrectAccessOfIndexableResource (m : IndexableResource State Resource Operation Position)
    (state : State) : Prop :=
  ∃ resource operation position,
    m.inScope state resource ∧ m.effective state resource operation position ∧
      ¬ m.within state resource operation position

theorem indexableAccess_safe_iff (m : IndexableResource State Resource Operation Position) (state : State) :
    ¬ IncorrectAccessOfIndexableResource m state ↔
      ∀ resource operation position, m.inScope state resource →
        m.effective state resource operation position → m.within state resource operation position := by
  constructor
  · intro safe resource operation position scope access
    exact Classical.byContradiction (fun outside => safe ⟨resource, operation, position, scope, access, outside⟩)
  · rintro sound ⟨resource, operation, position, scope, access, outside⟩
    exact outside (sound _ _ _ scope access)

end CWE
