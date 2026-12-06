import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.CWE124BufferUnderwrite

/-! CWE-126, Variant. A read is at or after the first position beyond the buffer. -/
namespace CWE

abbrev BufferOverread (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset,
    m.reads request buffer offset ∧ (m.extent buffer : Int) ≤ offset

theorem bufferOverread_implies_outOfBoundsRead
    {m : BufferAccess Request Buffer} {request : Request} (h : BufferOverread m request) :
    OutOfBoundsRead m request := by
  rcases h.2 with ⟨buffer, offset, read, beyond⟩
  exact ⟨h.1, buffer, offset, read, (bufferPosition_invalid_iff _ _).mpr (Or.inr beyond)⟩

end CWE
