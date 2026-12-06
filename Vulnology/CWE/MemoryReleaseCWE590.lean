import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.MemoryReleaseCWE762

/-! CWE-590, Variant, Incomplete. A real free-family invocation receives a
pointer to the same actual nonheap storage. Storage comes from the original
allocation/initialization semantics, not names, pointer syntax or an inferred
implementation detail of new/malloc. -/
namespace CWE

abbrev FreeOfNonheapMemory
    (m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt)
    (original : Moment) (attempt : Attempt) : Prop :=
  ∃ resource allocator current pointer deallocator,
    m.Bound original attempt resource allocator current pointer deallocator ∧
    m.nonHeap resource ∧ m.freeRoutine deallocator

theorem freeOfNonheap_with_incompatible_original_method_implies_mismatchedMemoryRelease
    {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original attempt}
    (wrong : FreeOfNonheapMemory m original attempt)
    (incompatible : ∀ resource allocator current pointer deallocator,
      m.Bound original attempt resource allocator current pointer deallocator →
      m.nonHeap resource → m.freeRoutine deallocator → ¬ m.paired allocator deallocator) :
    MismatchedMemoryRelease m original attempt := by
  rcases wrong with ⟨resource, allocator, current, pointer, deallocator, bound, nonheap, free⟩
  exact ⟨resource, allocator, current, pointer, deallocator, bound,
    incompatible resource allocator current pointer deallocator bound nonheap free⟩

end CWE
