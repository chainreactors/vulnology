import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.CWE126BufferOverread

/-! CWE-127, Variant. A read precedes the beginning of the intended buffer. -/
namespace CWE

abbrev BufferUnderread (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset, m.reads request buffer offset ∧ offset < 0

theorem bufferUnderread_implies_outOfBoundsRead
    {m : BufferAccess Request Buffer} {request : Request} (h : BufferUnderread m request) :
    OutOfBoundsRead m request := by
  rcases h.2 with ⟨buffer, offset, read, negative⟩
  exact ⟨h.1, buffer, offset, read, (bufferPosition_invalid_iff _ _).mpr (Or.inl negative)⟩

theorem outOfBoundsRead_iff_overread_or_underread
    {m : BufferAccess Request Buffer} {request : Request} :
    OutOfBoundsRead m request ↔ BufferOverread m request ∨ BufferUnderread m request := by
  constructor
  · rintro ⟨scope, buffer, offset, read, invalid⟩
    rcases (bufferPosition_invalid_iff _ _).mp invalid with below | beyond
    · exact Or.inr ⟨scope, buffer, offset, read, below⟩
    · exact Or.inl ⟨scope, buffer, offset, read, beyond⟩
  · rintro (beyond | below)
    · exact bufferOverread_implies_outOfBoundsRead beyond
    · exact bufferUnderread_implies_outOfBoundsRead below

end CWE
