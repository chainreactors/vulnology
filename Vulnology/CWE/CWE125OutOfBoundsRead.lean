import Vulnology.CWE.CWE119BufferBounds

/-! CWE-125, Base. Reads outside either end of the intended buffer. -/
namespace CWE

abbrev OutOfBoundsRead (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset,
    m.reads request buffer offset ∧ ¬ BufferPositionValid (m.extent buffer) offset

theorem outOfBoundsRead_implies_improperBufferBounds
    {m : BufferAccess Request Buffer} {request : Request} (h : OutOfBoundsRead m request) :
    ImproperBufferBounds m request := by
  rcases h.2 with ⟨buffer, offset, read, invalid⟩
  exact ⟨h.1, buffer, offset, Or.inl read, invalid⟩

end CWE
