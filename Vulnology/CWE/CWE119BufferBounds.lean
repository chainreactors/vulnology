import Vulnology.CWE.BufferBounds

/-! CWE-119, Class. An actual read/write touches a position outside the
intended buffer. Missing checks alone do not establish an out-of-bounds access. -/
namespace CWE

abbrev ImproperBufferBounds (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  m.inScope request ∧ ∃ buffer offset,
    (m.reads request buffer offset ∨ m.writes request buffer offset) ∧
      ¬ BufferPositionValid (m.extent buffer) offset

theorem boundedAccesses_exclude_improperBufferBounds
    {m : BufferAccess Request Buffer}
    (reads : ∀ request buffer offset, m.inScope request → m.reads request buffer offset →
      BufferPositionValid (m.extent buffer) offset)
    (writes : ∀ request buffer offset, m.inScope request → m.writes request buffer offset →
      BufferPositionValid (m.extent buffer) offset) (request : Request) :
    ¬ ImproperBufferBounds m request := by
  rintro ⟨scope, buffer, offset, access, invalid⟩
  rcases access with read | write
  · exact invalid (reads request buffer offset scope read)
  · exact invalid (writes request buffer offset scope write)

end CWE
