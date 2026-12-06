import Vulnology.CWE.BufferAccessRules
import Vulnology.Mod.BufferBoundaries

namespace CWE

theorem BufferBoundary.violation_implies_improperBounds
    {boundary : BufferBoundary} {m : BufferAccess Request Buffer} {request : Request}
    (wrong : boundary.Violation m request) : ImproperBufferBounds m request := by
  rcases wrong with ⟨scope, buffer, offset, touched, crossed⟩
  exact ⟨scope, buffer, offset, touched, BufferBoundary.crossed_excludes_valid crossed⟩

theorem improperBounds_iff_before_or_after {m : BufferAccess Request Buffer} {request : Request} :
    ImproperBufferBounds m request ↔ AccessBeforeStartOfBuffer m request ∨ AccessAfterEndOfBuffer m request := by
  constructor
  · rintro ⟨scope, buffer, offset, touched, invalid⟩
    rcases (BufferBoundary.crossed_iff_invalid _ _).mpr invalid with before | after
    · exact Or.inl ⟨scope, buffer, offset, touched, before⟩
    · exact Or.inr ⟨scope, buffer, offset, touched, after⟩
  · rintro (before | after)
    · exact BufferBoundary.violation_implies_improperBounds before
    · exact BufferBoundary.violation_implies_improperBounds after

theorem beforeStart_iff_underread_or_underwrite {m : BufferAccess Request Buffer} {request : Request} :
    AccessBeforeStartOfBuffer m request ↔ BufferUnderread m request ∨ BufferUnderwrite m request := by
  constructor
  · rintro ⟨scope, buffer, offset, read | write, crossed⟩
    · exact Or.inl ⟨scope, buffer, offset, read, crossed⟩
    · exact Or.inr ⟨scope, buffer, offset, write, crossed⟩
  · rintro (⟨scope, buffer, offset, read, crossed⟩ | ⟨scope, buffer, offset, write, crossed⟩)
    · exact ⟨scope, buffer, offset, Or.inl read, crossed⟩
    · exact ⟨scope, buffer, offset, Or.inr write, crossed⟩

/-- The read/write split retains the same location and direction. A separate
out-of-bounds read cannot be borrowed to classify an unrelated past-end write. -/
theorem afterEnd_iff_overread_or_past_end_write {m : BufferAccess Request Buffer} {request : Request} :
    AccessAfterEndOfBuffer m request ↔ BufferOverread m request ∨
      (m.inScope request ∧ ∃ buffer offset, m.writes request buffer offset ∧ (m.extent buffer : Int) ≤ offset) := by
  constructor
  · rintro ⟨scope, buffer, offset, read | write, crossed⟩
    · exact Or.inl ⟨scope, buffer, offset, read, crossed⟩
    · exact Or.inr ⟨scope, buffer, offset, write, crossed⟩
  · rintro (⟨scope, buffer, offset, read, crossed⟩ | ⟨scope, buffer, offset, write, crossed⟩)
    · exact ⟨scope, buffer, offset, Or.inl read, crossed⟩
    · exact ⟨scope, buffer, offset, Or.inr write, crossed⟩

theorem BufferBoundary.violation_has_out_of_bounds_read_or_write
    {boundary : BufferBoundary} {m : BufferAccess Request Buffer} {request : Request}
    (wrong : boundary.Violation m request) : OutOfBoundsRead m request ∨ OutOfBoundsWrite m request :=
  improperBufferBounds_iff_read_or_write.mp (violation_implies_improperBounds wrong)

theorem safe_accesses_exclude_either_boundary
    {m : BufferAccess Request Buffer} {request : Request}
    (safe : ¬ ImproperBufferBounds m request) (boundary : BufferBoundary) : ¬ boundary.Violation m request :=
  fun wrong => safe (BufferBoundary.violation_implies_improperBounds wrong)

theorem stack_overflow_has_same_after_end_access
    {m : AllocatedBuffers Request Buffer Frame Allocator} {request : Request}
    (wrong : StackBufferOverflow m request) : AccessAfterEndOfBuffer m.access request := by
  rcases wrong with ⟨scope, buffer, _, offset, _, write, crossed⟩
  exact ⟨scope, buffer, offset, Or.inr write, crossed⟩

theorem heap_overflow_has_same_after_end_access
    {m : AllocatedBuffers Request Buffer Frame Allocator} {request : Request}
    (wrong : HeapBufferOverflow m request) : AccessAfterEndOfBuffer m.access request := by
  rcases wrong with ⟨scope, buffer, _, offset, _, write, crossed⟩
  exact ⟨scope, buffer, offset, Or.inr write, crossed⟩

end CWE
