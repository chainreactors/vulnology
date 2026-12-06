import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.CWE125OutOfBoundsRead

/-! CWE-787, Base. Writes outside either end of the intended buffer. -/
namespace CWE

abbrev OutOfBoundsWrite (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset,
    m.writes request buffer offset ∧ ¬ BufferPositionValid (m.extent buffer) offset

theorem outOfBoundsWrite_implies_improperBufferBounds
    {m : BufferAccess Request Buffer} {request : Request} (h : OutOfBoundsWrite m request) :
    ImproperBufferBounds m request := by
  rcases h.2 with ⟨buffer, offset, write, invalid⟩
  exact ⟨h.1, buffer, offset, Or.inr write, invalid⟩

theorem improperBufferBounds_iff_read_or_write
    {m : BufferAccess Request Buffer} {request : Request} :
    ImproperBufferBounds m request ↔ OutOfBoundsRead m request ∨ OutOfBoundsWrite m request := by
  constructor
  · rintro ⟨scope, buffer, offset, access, invalid⟩
    rcases access with read | write
    · exact Or.inl ⟨scope, buffer, offset, read, invalid⟩
    · exact Or.inr ⟨scope, buffer, offset, write, invalid⟩
  · rintro (read | write)
    · exact outOfBoundsRead_implies_improperBufferBounds read
    · exact outOfBoundsWrite_implies_improperBufferBounds write

end CWE
