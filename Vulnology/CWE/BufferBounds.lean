/-! Offsets are mathematical positions relative to the intended buffer start.
Buffer identity includes the allocation lifetime. The host binds actual reads,
writes, extents and storage provenance; allocation capacity of a surrounding
object does not replace the intended sub-buffer boundary. -/
namespace CWE

universe u v w z

def BufferPositionValid (extent : Nat) (offset : Int) : Prop :=
  0 ≤ offset ∧ offset < (extent : Int)

theorem bufferPosition_invalid_iff (extent : Nat) (offset : Int) :
    ¬ BufferPositionValid extent offset ↔ offset < 0 ∨ (extent : Int) ≤ offset := by
  unfold BufferPositionValid
  omega

structure BufferAccess (Request : Type u) (Buffer : Type v) where
  inScope : Request → Prop
  extent : Buffer → Nat
  reads : Request → Buffer → Int → Prop
  writes : Request → Buffer → Int → Prop

/-- Every touched location of a read/write belongs to the same intended
buffer. Pointer formation, a missing guard and a rejected attempt are not
themselves read/write observations. -/
def BufferAccess.touches (m : BufferAccess Request Buffer) (request : Request) (buffer : Buffer) (offset : Int) : Prop :=
  m.reads request buffer offset ∨ m.writes request buffer offset

structure AllocatedBuffers (Request : Type u) (Buffer : Type v)
    (Frame : Type w) (Allocator : Type z) where
  access : BufferAccess Request Buffer
  stackAllocation : Buffer → Frame → Prop
  heapAllocation : Buffer → Allocator → Prop

end CWE
