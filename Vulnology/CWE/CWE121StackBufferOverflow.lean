import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.CWE127BufferUnderread

/-! CWE-121, Variant. The same buffer written past its end was allocated on
the stack. A stack underwrite is not this past-the-end definition. -/
namespace CWE

abbrev StackBufferOverflow (m : AllocatedBuffers Request Buffer Frame Allocator)
    (request : Request) : Prop :=
  m.access.inScope request ∧ ∃ buffer frame offset,
    m.stackAllocation buffer frame ∧ m.access.writes request buffer offset ∧
      (m.access.extent buffer : Int) ≤ offset

theorem stackBufferOverflow_implies_outOfBoundsWrite
    {m : AllocatedBuffers Request Buffer Frame Allocator} {request : Request}
    (h : StackBufferOverflow m request) : OutOfBoundsWrite m.access request := by
  rcases h.2 with ⟨buffer, _, offset, _, write, beyond⟩
  exact ⟨h.1, buffer, offset, write, (bufferPosition_invalid_iff _ _).mpr (Or.inr beyond)⟩

end CWE
