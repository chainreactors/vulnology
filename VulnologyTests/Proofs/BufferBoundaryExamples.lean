import VulnologyExamples.BufferBoundaryExamples

namespace VulnologyTests.Proofs.BufferBoundaryExamples

theorem buffer_boundary_read_before_start : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer (raw extents) ⟨0, -1, false⟩
) :=
CWE.BufferBoundaryExamples.read_before_start

theorem buffer_boundary_write_before_start : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer (raw extents) ⟨0, -1, true⟩
) :=
CWE.BufferBoundaryExamples.write_before_start

theorem buffer_boundary_read_at_exclusive_end : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer (raw extents) ⟨0, 4, false⟩
) :=
CWE.BufferBoundaryExamples.read_at_exclusive_end

theorem buffer_boundary_stack_write_after_end : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer allocations.access ⟨0, 4, true⟩
) :=
CWE.BufferBoundaryExamples.stack_write_after_end

theorem buffer_boundary_heap_write_after_end : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer allocations.access ⟨1, 8, true⟩
) :=
CWE.BufferBoundaryExamples.heap_write_after_end

theorem buffer_boundary_all_valid_positions : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ (request : CWE.BufferExamples.Request), BufferPositionValid (extents request.target) request.offset → ∀ boundary : BufferBoundary, ¬ boundary.Violation (raw extents) request
) :=
CWE.BufferBoundaryExamples.safe_positions_have_neither_direction

theorem buffer_boundary_first_position_inside : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ boundary : BufferBoundary, ¬ boundary.Violation (raw extents) ⟨0, 0, false⟩
) :=
CWE.BufferBoundaryExamples.first_position_is_inside

theorem buffer_boundary_last_position_inside : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ boundary : BufferBoundary, ¬ boundary.Violation (raw extents) ⟨0, 3, true⟩
) :=
CWE.BufferBoundaryExamples.last_position_is_inside

theorem buffer_boundary_empty_buffer_after_end : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer (raw (fun _ => 0)) ⟨0, 0, false⟩
) :=
CWE.BufferBoundaryExamples.empty_buffer_has_no_first_element

theorem buffer_boundary_empty_buffer_not_before : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ¬ AccessBeforeStartOfBuffer (raw (fun _ => 0)) ⟨0, 0, false⟩
) :=
CWE.BufferBoundaryExamples.empty_buffer_zero_is_not_before

theorem buffer_boundary_address_is_not_access : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ (extents : Nat → Nat) (request : CWE.BufferExamples.Request) (boundary : BufferBoundary), ¬ boundary.Violation (addressOnly extents) request
) :=
CWE.BufferBoundaryExamples.one_past_address_without_access

theorem buffer_boundary_checked_consumption_safe : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ (extents : Nat → Nat) (request : CWE.BufferExamples.Request) (boundary : BufferBoundary), ¬ boundary.Violation (guarded extents) request
) :=
CWE.BufferBoundaryExamples.checked_consumption_excludes_both

theorem buffer_boundary_same_intended_extent : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer wrongBufferCheck ⟨0, 4, false⟩
) :=
CWE.BufferBoundaryExamples.larger_other_buffer_does_not_supply_extent

theorem buffer_boundary_other_buffer_can_be_valid : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ boundary : BufferBoundary, ¬ boundary.Violation (raw extents) ⟨1, 4, false⟩
) :=
CWE.BufferBoundaryExamples.same_position_can_be_valid_for_another_buffer

theorem buffer_boundary_outside_scope : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ∀ boundary : BufferBoundary, ¬ boundary.Violation { raw extents with inScope := fun _ => False } ⟨0, -1, false⟩
) :=
CWE.BufferBoundaryExamples.outside_selected_scope

theorem buffer_boundary_request_may_cross_both : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer mixed () ∧ AccessAfterEndOfBuffer mixed ()
) :=
CWE.BufferBoundaryExamples.a_request_can_cross_both_boundaries

theorem buffer_boundary_preserve_read_identity : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer mixed () ∧ OutOfBoundsRead mixed () ∧ ¬ BufferOverread mixed ()
) :=
CWE.BufferBoundaryExamples.past_end_write_does_not_reclassify_separate_read

theorem buffer_boundary_preserve_write_identity : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer mixed () ∧ OutOfBoundsWrite mixed () ∧ ¬ BufferUnderwrite mixed ()
) :=
CWE.BufferBoundaryExamples.before_start_read_does_not_reclassify_separate_write

theorem case_119_write_only_without_read : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ImproperBufferBounds (raw extents) ⟨0,4,true⟩ ∧ ¬ OutOfBoundsRead (raw extents) ⟨0,4,true⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in by
  refine ⟨outOfBoundsWrite_implies_improperBufferBounds stack_lifts_to_write, ?_⟩
  rintro ⟨_, _, _, read, _⟩
  exact Bool.noConfusion read.1

theorem case_119_read_only_without_write : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ImproperBufferBounds (raw extents) ⟨0,4,false⟩ ∧ ¬ OutOfBoundsWrite (raw extents) ⟨0,4,false⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ⟨read_lifts_to_bounds, read_is_not_write⟩

theorem case_119_zero_offset_without_before_start : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ImproperBufferBounds (raw (fun _ => 0)) ⟨0,0,false⟩ ∧ ¬ AccessBeforeStartOfBuffer (raw (fun _ => 0)) ⟨0,0,false⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ⟨outOfBoundsRead_implies_improperBufferBounds empty_buffer_has_no_position, empty_buffer_zero_is_not_before⟩

theorem case_119_negative_offset_without_past_end : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ImproperBufferBounds (raw extents) ⟨0,-1,false⟩ ∧ ¬ AccessAfterEndOfBuffer (raw extents) ⟨0,-1,false⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in by
  refine ⟨outOfBoundsRead_implies_improperBufferBounds (bufferUnderread_implies_outOfBoundsRead before_start_read), ?_⟩
  rintro ⟨_, b, p, (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩), crossed⟩ <;> exact (by decide : ¬ (4 : Int) ≤ -1) crossed

theorem case_125_past_end_without_underread : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in OutOfBoundsRead (raw extents) ⟨0,4,false⟩ ∧ ¬ BufferUnderread (raw extents) ⟨0,4,false⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in by
  refine ⟨bufferOverread_implies_outOfBoundsRead past_end_read, ?_⟩
  rintro ⟨_, _, _, ⟨_, _, rfl⟩, below⟩
  exact (by decide : ¬ (4 : Int) < 0) below

theorem case_786_write_only_without_underread : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer (raw extents) ⟨0,-1,true⟩ ∧ ¬ BufferUnderread (raw extents) ⟨0,-1,true⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in by
  refine ⟨write_before_start, ?_⟩
  rintro ⟨_, _, _, read, _⟩
  exact Bool.noConfusion read.1

theorem case_787_other_allocation_without_121 : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in OutOfBoundsWrite allocations.access ⟨1,8,true⟩ ∧ ¬ StackBufferOverflow allocations ⟨1,8,true⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ⟨heapBufferOverflow_implies_outOfBoundsWrite heap_past_end, other_stack_buffer_does_not_classify_heap_write.2⟩

theorem case_788_other_allocation_without_121 : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer allocations.access ⟨1,8,true⟩ ∧ ¬ StackBufferOverflow allocations ⟨1,8,true⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ⟨heap_write_after_end, other_stack_buffer_does_not_classify_heap_write.2⟩

theorem case_787_other_allocation_without_122 : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in OutOfBoundsWrite allocations.access ⟨0,4,true⟩ ∧ ¬ HeapBufferOverflow allocations ⟨0,4,true⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ⟨stack_lifts_to_write, stack_write_is_not_heap_write⟩

theorem case_788_other_allocation_without_122 : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer allocations.access ⟨0,4,true⟩ ∧ ¬ HeapBufferOverflow allocations ⟨0,4,true⟩
) :=
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ⟨stack_write_after_end, stack_write_is_not_heap_write⟩

end VulnologyTests.Proofs.BufferBoundaryExamples
