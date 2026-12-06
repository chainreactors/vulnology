import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.MemoryReleaseCWE763

/-! CWE-762, Variant, Incomplete. The actual release routine is incompatible
with the method originally allocating this same resource. The original
method may be automatic allocation; successful deallocation is not required. -/
namespace CWE

abbrev MismatchedMemoryRelease
    (m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt)
    (original : Moment) (attempt : Attempt) : Prop :=
  ∃ resource allocator current pointer deallocator,
    m.Bound original attempt resource allocator current pointer deallocator ∧ ¬ m.paired allocator deallocator

theorem mismatchedMemoryRelease_with_same_contract_implies_invalidMemoryRelease
    {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original attempt}
    (wrong : MismatchedMemoryRelease m original attempt)
    (sameContract : ∀ resource allocator current pointer deallocator,
      m.Bound original attempt resource allocator current pointer deallocator →
      m.contract resource original allocator attempt pointer deallocator → m.paired allocator deallocator) :
    InvalidMemoryRelease m original attempt := by
  rcases wrong with ⟨resource, allocator, current, pointer, deallocator, bound, incompatible⟩
  exact ⟨resource, allocator, current, pointer, deallocator, bound,
    fun correct => incompatible (sameContract resource allocator current pointer deallocator bound correct)⟩

end CWE
