import Vulnology.CWE.CWE118IndexableResource
import Vulnology.CWE.CWE119BufferBounds

namespace CWE

variable {Request : Type u} {Buffer : Type v}

/-- Restrict the effective operations to the byte positions touched by the
given observations. Both read and write use the same approved buffer extent. -/
def BufferAccess.indexed (m : BufferAccess Request Buffer) : IndexableResource Request Buffer Unit Int where
  inScope request _ := m.inScope request
  effective request buffer _ offset := m.touches request buffer offset
  within _ buffer _ offset := BufferPositionValid (m.extent buffer) offset

theorem incorrectIndexableAccess_iff_improperBufferBounds (m : BufferAccess Request Buffer) (request : Request) :
    IncorrectAccessOfIndexableResource m.indexed request ↔ ImproperBufferBounds m request := by
  constructor
  · rintro ⟨buffer, _, offset, scope, access, outside⟩
    exact ⟨scope, buffer, offset, access, outside⟩
  · rintro ⟨scope, buffer, offset, access, outside⟩
    exact ⟨buffer, (), offset, scope, access, outside⟩

end CWE
