import Vulnology.CWE.BufferAccessRules

namespace CWE.BufferExamples

structure Request where
  target : Nat
  offset : Int
  write : Bool

abbrev raw (extents : Nat → Nat) : BufferAccess Request Nat where
  inScope := fun _ => True
  extent := extents
  reads := fun request buffer offset => request.write = false ∧
    buffer = request.target ∧ offset = request.offset
  writes := fun request buffer offset => request.write = true ∧
    buffer = request.target ∧ offset = request.offset

def checkedIndex (extent : Nat) (offset : Int) : Option Int :=
  if 0 ≤ offset ∧ offset < (extent : Int) then some offset else none

theorem checkedIndex_returns_valid {extent : Nat} {offset returned : Int}
    (delivered : checkedIndex extent offset = some returned) : BufferPositionValid extent returned := by
  unfold checkedIndex at delivered
  split at delivered
  next valid =>
    have equal := Option.some.inj delivered
    exact equal ▸ valid
  next => cases delivered

abbrev guarded (extents : Nat → Nat) : BufferAccess Request Nat where
  inScope := fun _ => True
  extent := extents
  reads := fun request buffer offset => request.write = false ∧ buffer = request.target ∧
    checkedIndex (extents request.target) request.offset = some offset
  writes := fun request buffer offset => request.write = true ∧ buffer = request.target ∧
    checkedIndex (extents request.target) request.offset = some offset

theorem guarded_all_buffers_safe (extents : Nat → Nat) (request : Request) :
    ¬ ImproperBufferBounds (guarded extents) request := by
  apply boundedAccesses_exclude_improperBufferBounds
  · rintro current buffer offset _ ⟨_, rfl, delivered⟩
    exact checkedIndex_returns_valid delivered
  · rintro current buffer offset _ ⟨_, rfl, delivered⟩
    exact checkedIndex_returns_valid delivered

def extents (buffer : Nat) : Nat := if buffer = 0 then 4 else 8

abbrev allocations : AllocatedBuffers Request Nat Nat Nat where
  access := raw extents
  stackAllocation := fun buffer frame => buffer = 0 ∧ frame = 7
  heapAllocation := fun buffer allocator => buffer = 1 ∧ allocator = 9

theorem past_end_read : BufferOverread (raw extents) ⟨0, 4, false⟩ :=
  ⟨trivial, 0, 4, ⟨rfl, rfl, rfl⟩, by decide⟩

theorem before_start_read : BufferUnderread (raw extents) ⟨0, -1, false⟩ :=
  ⟨trivial, 0, -1, ⟨rfl, rfl, rfl⟩, by decide⟩

theorem before_start_write : BufferUnderwrite (raw extents) ⟨0, -1, true⟩ :=
  ⟨trivial, 0, -1, ⟨rfl, rfl, rfl⟩, by decide⟩

theorem stack_past_end : StackBufferOverflow allocations ⟨0, 4, true⟩ :=
  ⟨trivial, 0, 7, 4, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide⟩

theorem heap_past_end : HeapBufferOverflow allocations ⟨1, 8, true⟩ :=
  ⟨trivial, 1, 9, 8, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide⟩

theorem read_lifts_to_bounds : ImproperBufferBounds (raw extents) ⟨0, 4, false⟩ :=
  outOfBoundsRead_implies_improperBufferBounds (bufferOverread_implies_outOfBoundsRead past_end_read)

theorem stack_lifts_to_write : OutOfBoundsWrite (raw extents) ⟨0, 4, true⟩ :=
  stackBufferOverflow_implies_outOfBoundsWrite stack_past_end

theorem underwrite_is_not_past_end :
    BufferUnderwrite (raw extents) ⟨0, -1, true⟩ ∧
      ¬ StackBufferOverflow allocations ⟨0, -1, true⟩ := by
  refine ⟨before_start_write, ?_⟩
  rintro ⟨_, buffer, _, offset, _, ⟨_, target, position⟩, beyond⟩
  have targetZero : buffer = 0 := target
  have negative : offset = -1 := position
  rw [targetZero, negative] at beyond
  change (4 : Int) ≤ -1 at beyond
  omega

theorem other_stack_buffer_does_not_classify_heap_write :
    HeapBufferOverflow allocations ⟨1, 8, true⟩ ∧
      ¬ StackBufferOverflow allocations ⟨1, 8, true⟩ := by
  refine ⟨heap_past_end, ?_⟩
  rintro ⟨_, buffer, _, _, ⟨onStack, _⟩, ⟨_, target, _⟩, _⟩
  have zero : buffer = 0 := onStack
  have one : buffer = 1 := target
  omega

theorem stack_write_is_not_heap_write :
    ¬ HeapBufferOverflow allocations ⟨0, 4, true⟩ := by
  rintro ⟨_, buffer, _, _, ⟨onHeap, _⟩, ⟨_, target, _⟩, _⟩
  have one : buffer = 1 := onHeap
  have zero : buffer = 0 := target
  omega

theorem empty_buffer_has_no_position : OutOfBoundsRead (raw (fun _ => 0)) ⟨0, 0, false⟩ :=
  ⟨trivial, 0, 0, ⟨rfl, rfl, rfl⟩, by change ¬ (0 ≤ (0 : Int) ∧ 0 < 0); decide⟩

abbrev addressOnly (extents : Nat → Nat) : BufferAccess Request Nat where
  inScope := fun _ => True
  extent := extents
  reads := fun _ _ _ => False
  writes := fun _ _ _ => False

theorem address_formation_is_not_an_access (extents : Nat → Nat) (request : Request) :
    ¬ ImproperBufferBounds (addressOnly extents) request := by
  rintro ⟨_, _, _, access, _⟩
  exact access.elim id id

abbrev wrongBufferCheck : BufferAccess Request Nat where
  inScope := fun _ => True
  extent := extents
  reads := fun request buffer offset => request.write = false ∧ buffer = request.target ∧
    checkedIndex (extents 1) request.offset = some offset
  writes := fun _ _ _ => False

theorem checking_another_buffer_is_not_sufficient : OutOfBoundsRead wrongBufferCheck ⟨0, 4, false⟩ :=
  ⟨trivial, 0, 4, ⟨rfl, rfl, rfl⟩, by change ¬ (0 ≤ (4 : Int) ∧ 4 < 4); decide⟩

theorem read_is_not_write : ¬ OutOfBoundsWrite (raw extents) ⟨0, 4, false⟩ := by
  rintro ⟨_, _, _, ⟨impossible, _, _⟩, _⟩
  cases impossible

end CWE.BufferExamples
