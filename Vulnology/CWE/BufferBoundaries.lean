import Vulnology.Theories.Material
import Vulnology.CWE.BufferBounds

namespace CWE

/-- Positions are relative to the intended buffer, including its lifetime.
The upper endpoint is exclusive: `extent` is already past the last element.
This classifies a position; it does not assert that an access occurred. -/
inductive BufferBoundary where
  | beforeStart | afterEnd
  deriving DecidableEq, Lean.FromJson

def BufferBoundary.crossed : BufferBoundary → Nat → Int → Prop
  | .beforeStart, _, offset => offset < 0
  | .afterEnd, extent, offset => (extent : Int) ≤ offset

instance (boundary : BufferBoundary) (extent : Nat) (offset : Int) :
    Decidable (boundary.crossed extent offset) := by
  cases boundary <;> unfold BufferBoundary.crossed <;> infer_instance

theorem BufferBoundary.crossed_iff_invalid (extent : Nat) (offset : Int) :
    BufferBoundary.beforeStart.crossed extent offset ∨ BufferBoundary.afterEnd.crossed extent offset ↔
      ¬ BufferPositionValid extent offset := (bufferPosition_invalid_iff extent offset).symm

theorem BufferBoundary.crossed_excludes_valid {boundary : BufferBoundary} {extent : Nat} {offset : Int}
    (crossed : boundary.crossed extent offset) : ¬ BufferPositionValid extent offset := by
  apply (BufferBoundary.crossed_iff_invalid extent offset).mp
  cases boundary with
  | beforeStart => exact Or.inl crossed
  | afterEnd => exact Or.inr crossed

theorem BufferBoundary.same_position_cannot_cross_both (extent : Nat) (offset : Int) :
    ¬ (BufferBoundary.beforeStart.crossed extent offset ∧ BufferBoundary.afterEnd.crossed extent offset) := by
  simp only [BufferBoundary.crossed]
  omega

def BufferBoundary.Violation (boundary : BufferBoundary) (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset, m.touches request buffer offset ∧ boundary.crossed (m.extent buffer) offset

end CWE
