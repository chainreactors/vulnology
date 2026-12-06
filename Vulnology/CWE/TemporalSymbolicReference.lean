import Vulnology.Mod.ReferenceResolution

namespace CWE

/-- A fixed symbolic reference designates an object across uses. The
continuation relation binds two feasible resolutions of that same reference
on one history, including their resource identities. -/
structure TemporalSymbolicReference (Occurrence Name Resource : Type) where
  reference : ReferenceResolution Occurrence Name Resource
  fixedForObject : Occurrence → Name → Prop
  continues : Occurrence → Name → Resource → Occurrence → Resource → Prop

/-- CWE-386. The original object is used. A later resolution can denote
another object, even before the latter object has been used. -/
def SymbolicNameNotMappingToCorrectObject (m : TemporalSymbolicReference E N R) (e : E) : Prop :=
  m.reference.inScope e ∧ ∃ name a later b,
    m.fixedForObject e name ∧ m.reference.supplied e name ∧ m.reference.resolves e name a ∧
    m.reference.uses e name a ∧ e ≠ later ∧ m.continues e name a later b ∧
    m.reference.resolves later name b ∧ a ≠ b

theorem symbolic_change_with_outside_use {m : TemporalSymbolicReference E N R} {e : E}
    (change : SymbolicNameNotMappingToCorrectObject m e)
    (binding : ∀ n a later b, m.continues e n a later b → a ≠ b →
      m.reference.inScope later ∧ m.reference.supplied later n ∧
      m.reference.uses later n b ∧ ¬ m.reference.intended later b) :
    ∃ later, IncorrectlyResolvedReference m.reference later := by
  obtain ⟨_, n, a, later, b, _, _, _, _, _, follows, resolved, changed⟩ := change
  obtain ⟨scope, supplied, used, outside⟩ := binding n a later b follows changed
  exact ⟨later, scope, n, b, supplied, resolved, used, outside⟩

end CWE
