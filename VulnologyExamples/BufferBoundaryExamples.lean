import Vulnology.CWE.BufferBoundaryRelations
import VulnologyExamples.BufferBoundsExamples

namespace CWE.BufferBoundaryExamples

open BufferExamples

theorem read_before_start : AccessBeforeStartOfBuffer (raw extents) ⟨0, -1, false⟩ :=
  beforeStart_iff_underread_or_underwrite.mpr (Or.inl before_start_read)

theorem write_before_start : AccessBeforeStartOfBuffer (raw extents) ⟨0, -1, true⟩ :=
  beforeStart_iff_underread_or_underwrite.mpr (Or.inr before_start_write)

theorem read_at_exclusive_end : AccessAfterEndOfBuffer (raw extents) ⟨0, 4, false⟩ :=
  afterEnd_iff_overread_or_past_end_write.mpr (Or.inl past_end_read)

theorem stack_write_after_end : AccessAfterEndOfBuffer allocations.access ⟨0, 4, true⟩ :=
  stack_overflow_has_same_after_end_access stack_past_end

theorem heap_write_after_end : AccessAfterEndOfBuffer allocations.access ⟨1, 8, true⟩ :=
  heap_overflow_has_same_after_end_access heap_past_end

theorem safe_positions_have_neither_direction (request : BufferExamples.Request)
    (valid : BufferPositionValid (extents request.target) request.offset) (boundary : BufferBoundary) :
    ¬ boundary.Violation (raw extents) request := by
  rintro ⟨_, buffer, offset, (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩), crossed⟩ <;>
    exact BufferBoundary.crossed_excludes_valid crossed valid

theorem first_position_is_inside (boundary : BufferBoundary) :
    ¬ boundary.Violation (raw extents) ⟨0, 0, false⟩ :=
  safe_positions_have_neither_direction _ (by unfold BufferPositionValid; decide) boundary

theorem last_position_is_inside (boundary : BufferBoundary) :
    ¬ boundary.Violation (raw extents) ⟨0, 3, true⟩ :=
  safe_positions_have_neither_direction _ (by unfold BufferPositionValid; decide) boundary

theorem empty_buffer_has_no_first_element : AccessAfterEndOfBuffer (raw (fun _ => 0)) ⟨0, 0, false⟩ :=
  ⟨trivial, 0, 0, Or.inl ⟨rfl, rfl, rfl⟩, by decide⟩

theorem empty_buffer_zero_is_not_before : ¬ AccessBeforeStartOfBuffer (raw (fun _ => 0)) ⟨0, 0, false⟩ := by
  rintro ⟨_, _, offset, (⟨_, _, position⟩ | ⟨_, _, position⟩), crossed⟩ <;>
    simp [BufferBoundary.crossed, position] at crossed

theorem one_past_address_without_access (extents : Nat → Nat) (request : BufferExamples.Request)
    (boundary : BufferBoundary) : ¬ boundary.Violation (addressOnly extents) request :=
  safe_accesses_exclude_either_boundary (address_formation_is_not_an_access extents request) boundary

theorem checked_consumption_excludes_both (extents : Nat → Nat) (request : BufferExamples.Request)
    (boundary : BufferBoundary) : ¬ boundary.Violation (guarded extents) request :=
  safe_accesses_exclude_either_boundary (guarded_all_buffers_safe extents request) boundary

theorem larger_other_buffer_does_not_supply_extent :
    AccessAfterEndOfBuffer wrongBufferCheck ⟨0, 4, false⟩ :=
  ⟨trivial, 0, 4, Or.inl ⟨rfl, rfl, rfl⟩, by decide⟩

theorem same_position_can_be_valid_for_another_buffer (boundary : BufferBoundary) :
    ¬ boundary.Violation (raw extents) ⟨1, 4, false⟩ :=
  safe_positions_have_neither_direction _ (by unfold BufferPositionValid; decide) boundary

theorem outside_selected_scope (boundary : BufferBoundary) :
    ¬ boundary.Violation { raw extents with inScope := fun _ => False } ⟨0, -1, false⟩ := by
  rintro ⟨impossible, _⟩
  exact impossible

/-- A request may contain several accesses, with independent buffer and
operation identities. Direction is exclusive per position, not per request. -/
def mixed : BufferAccess Unit Nat where
  inScope _ := True
  extent := extents
  reads _ buffer offset := buffer = 0 ∧ offset = -1
  writes _ buffer offset := buffer = 1 ∧ offset = 8

theorem a_request_can_cross_both_boundaries :
    AccessBeforeStartOfBuffer mixed () ∧ AccessAfterEndOfBuffer mixed () :=
  ⟨⟨trivial, 0, -1, Or.inl ⟨rfl, rfl⟩, by decide⟩,
    ⟨trivial, 1, 8, Or.inr ⟨rfl, rfl⟩, by decide⟩⟩

theorem past_end_write_does_not_reclassify_separate_read :
    AccessAfterEndOfBuffer mixed () ∧ OutOfBoundsRead mixed () ∧ ¬ BufferOverread mixed () := by
  refine ⟨a_request_can_cross_both_boundaries.2, ?_, ?_⟩
  · exact ⟨trivial, 0, -1, ⟨rfl, rfl⟩, by unfold BufferPositionValid; decide⟩
  · rintro ⟨_, buffer, offset, ⟨rfl, rfl⟩, beyond⟩
    change (4 : Int) ≤ -1 at beyond
    omega

theorem before_start_read_does_not_reclassify_separate_write :
    AccessBeforeStartOfBuffer mixed () ∧ OutOfBoundsWrite mixed () ∧ ¬ BufferUnderwrite mixed () := by
  refine ⟨a_request_can_cross_both_boundaries.1, ?_, ?_⟩
  · exact ⟨trivial, 1, 8, ⟨rfl, rfl⟩, by unfold BufferPositionValid; decide⟩
  · rintro ⟨_, buffer, offset, ⟨rfl, rfl⟩, below⟩
    change (8 : Int) < 0 at below
    omega

end CWE.BufferBoundaryExamples
