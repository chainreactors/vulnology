import Vulnology.CWE.BufferBoundaryRelations

namespace VulnologyTests.Proofs.BufferBoundaryRelations

theorem buffer_boundary_partition_of_invalid_positions : (
open CWE in ∀ (extent : Nat) (offset : Int), BufferBoundary.beforeStart.crossed extent offset ∨ BufferBoundary.afterEnd.crossed extent offset ↔ ¬ BufferPositionValid extent offset
) :=
CWE.BufferBoundary.crossed_iff_invalid

theorem buffer_boundary_same_position_exclusive : (
open CWE in ∀ (extent : Nat) (offset : Int), ¬ (BufferBoundary.beforeStart.crossed extent offset ∧ BufferBoundary.afterEnd.crossed extent offset)
) :=
CWE.BufferBoundary.same_position_cannot_cross_both

theorem buffer_boundary_bounds_partition : (
open CWE in ∀ (m : BufferAccess Nat Nat) (request : Nat), ImproperBufferBounds m request ↔ AccessBeforeStartOfBuffer m request ∨ AccessAfterEndOfBuffer m request
) :=
by intro m request; exact CWE.improperBounds_iff_before_or_after

theorem buffer_boundary_before_read_write_partition : (
open CWE in ∀ (m : BufferAccess Nat Nat) (request : Nat), AccessBeforeStartOfBuffer m request ↔ BufferUnderread m request ∨ BufferUnderwrite m request
) :=
by intro m request; exact CWE.beforeStart_iff_underread_or_underwrite

theorem buffer_boundary_after_read_write_partition : (
open CWE in ∀ (m : BufferAccess Nat Nat) (request : Nat), AccessAfterEndOfBuffer m request ↔ BufferOverread m request ∨ (m.inScope request ∧ ∃ buffer offset, m.writes request buffer offset ∧ (m.extent buffer : Int) ≤ offset)
) :=
by intro m request; exact CWE.afterEnd_iff_overread_or_past_end_write

theorem buffer_boundary_same_witness_reaches_read_or_write : (
open CWE in ∀ (boundary : BufferBoundary) (m : BufferAccess Nat Nat) (request : Nat), boundary.Violation m request → OutOfBoundsRead m request ∨ OutOfBoundsWrite m request
) :=
by intro boundary m request wrong; exact CWE.BufferBoundary.violation_has_out_of_bounds_read_or_write wrong

theorem case_125_to_119_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, OutOfBoundsRead m q → ImproperBufferBounds m q
) :=
open CWE in outOfBoundsRead_implies_improperBufferBounds

theorem case_787_to_119_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, OutOfBoundsWrite m q → ImproperBufferBounds m q
) :=
open CWE in outOfBoundsWrite_implies_improperBufferBounds

theorem case_786_to_119_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, AccessBeforeStartOfBuffer m q → ImproperBufferBounds m q
) :=
open CWE in fun h => improperBounds_iff_before_or_after.mpr (Or.inl h)

theorem case_788_to_119_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, AccessAfterEndOfBuffer m q → ImproperBufferBounds m q
) :=
open CWE in fun h => improperBounds_iff_before_or_after.mpr (Or.inr h)

theorem case_121_to_787_same_access : (
open CWE in ∀ {R B F A : Type} {m : AllocatedBuffers R B F A} {q : R}, StackBufferOverflow m q → OutOfBoundsWrite m.access q
) :=
open CWE in stackBufferOverflow_implies_outOfBoundsWrite

theorem case_121_to_788_same_access : (
open CWE in ∀ {R B F A : Type} {m : AllocatedBuffers R B F A} {q : R}, StackBufferOverflow m q → AccessAfterEndOfBuffer m.access q
) :=
open CWE in stack_overflow_has_same_after_end_access

theorem case_122_to_787_same_access : (
open CWE in ∀ {R B F A : Type} {m : AllocatedBuffers R B F A} {q : R}, HeapBufferOverflow m q → OutOfBoundsWrite m.access q
) :=
open CWE in heapBufferOverflow_implies_outOfBoundsWrite

theorem case_122_to_788_same_access : (
open CWE in ∀ {R B F A : Type} {m : AllocatedBuffers R B F A} {q : R}, HeapBufferOverflow m q → AccessAfterEndOfBuffer m.access q
) :=
open CWE in heap_overflow_has_same_after_end_access

theorem case_124_to_786_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, BufferUnderwrite m q → AccessBeforeStartOfBuffer m q
) :=
open CWE in fun h => beforeStart_iff_underread_or_underwrite.mpr (Or.inr h)

theorem case_124_to_787_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, BufferUnderwrite m q → OutOfBoundsWrite m q
) :=
open CWE in bufferUnderwrite_implies_outOfBoundsWrite

theorem case_126_to_125_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, BufferOverread m q → OutOfBoundsRead m q
) :=
open CWE in bufferOverread_implies_outOfBoundsRead

theorem case_126_to_788_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, BufferOverread m q → AccessAfterEndOfBuffer m q
) :=
open CWE in fun h => afterEnd_iff_overread_or_past_end_write.mpr (Or.inl h)

theorem case_127_to_125_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, BufferUnderread m q → OutOfBoundsRead m q
) :=
open CWE in bufferUnderread_implies_outOfBoundsRead

theorem case_127_to_786_same_access : (
open CWE in ∀ {R B : Type} {m : BufferAccess R B} {q : R}, BufferUnderread m q → AccessBeforeStartOfBuffer m q
) :=
open CWE in fun h => beforeStart_iff_underread_or_underwrite.mpr (Or.inl h)

end VulnologyTests.Proofs.BufferBoundaryRelations
