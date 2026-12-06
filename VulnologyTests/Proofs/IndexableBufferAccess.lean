import Vulnology.CWE.IndexableBufferAccess

namespace VulnologyTests.Proofs.IndexableBufferAccess

theorem indexable_resource_buffer_specialization : (
open CWE in ∀ (m : BufferAccess Unit Nat) r, IncorrectAccessOfIndexableResource m.indexed r ↔ ImproperBufferBounds m r
) :=
CWE.incorrectIndexableAccess_iff_improperBufferBounds

end VulnologyTests.Proofs.IndexableBufferAccess
