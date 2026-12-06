import Vulnology.CWE.CWE193OffByOne

namespace CWE.BoundCalculation

/-- A calculated bound for one occurrence. Its specification is independent
of the stored result. Computing the bound already supplies the child evidence. -/
abbrev observed (expected actual : Int) (use : Option SensitiveUse) : BoundCalculation Unit where
  calculation := {
    inScope := fun _ => True
    produced := fun _ v => v = actual
    correct := fun _ v => v = expected
    consumed := fun _ v u => v = actual ∧ use = some u }
  expected := fun _ => expected
  correctBound := fun _ _ => Iff.rfl

theorem observed_iff (expected actual use) :
    OffByOne (observed expected actual use) () ↔ actual = expected + 1 ∨ actual = expected - 1 := by
  change (True ∧ ∃ v, (v = actual ∨ ∃ u, v = actual ∧ use = some u) ∧ _) ↔ _
  constructor
  · rintro ⟨_, v, (rfl | ⟨_, rfl, _⟩), diff⟩ <;> exact diff
  · exact fun diff => ⟨trivial, actual, Or.inl rfl, diff⟩

theorem incorrect_of_observed_offByOne (expected actual) (use : SensitiveUse)
    (bad : OffByOne (observed expected actual (some use)) ()) :
    IncorrectCalculation (observed expected actual (some use)).calculation () :=
  ⟨trivial, actual, use, rfl, offByOne_value_incorrect ((observed_iff ..).mp bad), rfl, rfl⟩

theorem unused_excludes_parent (expected actual : Int) :
    ¬ IncorrectCalculation (observed expected actual none).calculation () := by
  rintro ⟨_, _, _, _, _, _, h⟩
  cases h

end CWE.BoundCalculation
