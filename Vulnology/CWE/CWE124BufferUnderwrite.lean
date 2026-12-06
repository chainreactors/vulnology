import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.CWE787OutOfBoundsWrite

/-! CWE-124, Base. A write precedes the beginning of the intended buffer. -/
namespace CWE

abbrev BufferUnderwrite (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset, m.writes request buffer offset ∧ offset < 0

theorem bufferUnderwrite_implies_outOfBoundsWrite
    {m : BufferAccess Request Buffer} {request : Request} (h : BufferUnderwrite m request) :
    OutOfBoundsWrite m request := by
  rcases h.2 with ⟨buffer, offset, write, negative⟩
  exact ⟨h.1, buffer, offset, write,
    (bufferPosition_invalid_iff _ _).mpr (Or.inl negative)⟩

end CWE
