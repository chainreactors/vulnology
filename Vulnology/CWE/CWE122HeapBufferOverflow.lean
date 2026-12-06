import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.CWE121StackBufferOverflow

/-! CWE-122, Variant. Allocation provenance and the past-the-end write must
belong to the same buffer lifetime. -/
namespace CWE

abbrev HeapBufferOverflow (m : AllocatedBuffers Request Buffer Frame Allocator)
    (request : Request) : Prop :=
  m.access.inScope request ∧ ∃ buffer allocator offset,
    m.heapAllocation buffer allocator ∧ m.access.writes request buffer offset ∧
      (m.access.extent buffer : Int) ≤ offset

theorem heapBufferOverflow_implies_outOfBoundsWrite
    {m : AllocatedBuffers Request Buffer Frame Allocator} {request : Request}
    (h : HeapBufferOverflow m request) : OutOfBoundsWrite m.access request := by
  rcases h.2 with ⟨buffer, _, offset, _, write, beyond⟩
  exact ⟨h.1, buffer, offset, write, (bufferPosition_invalid_iff _ _).mpr (Or.inr beyond)⟩

end CWE
