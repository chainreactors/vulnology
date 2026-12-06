import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.MemoryReleaseCWE590

/-! CWE-761, Variant, Incomplete. An actual free-family call receives a
non-start pointer derived from this same actual heap buffer. A different
resource, a cast alone or a safe pre-call refusal is insufficient. -/
namespace CWE

abbrev FreeOfNonstartPointer
    (m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt)
    (original : Moment) (attempt : Attempt) : Prop :=
  ∃ resource allocator current pointer deallocator,
    m.Bound original attempt resource allocator current pointer deallocator ∧
    m.heap resource ∧ m.freeRoutine deallocator ∧ ¬ m.bufferStart resource pointer

theorem freeOfNonstart_with_same_contract_implies_invalidMemoryRelease
    {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original attempt}
    (wrong : FreeOfNonstartPointer m original attempt)
    (sameContract : ∀ resource allocator current pointer deallocator,
      m.Bound original attempt resource allocator current pointer deallocator →
      m.contract resource original allocator attempt pointer deallocator → m.bufferStart resource pointer) :
    InvalidMemoryRelease m original attempt := by
  rcases wrong with ⟨resource, allocator, current, pointer, deallocator, bound, _, _, nonstart⟩
  exact ⟨resource, allocator, current, pointer, deallocator, bound,
    fun correct => nonstart (sameContract resource allocator current pointer deallocator bound correct)⟩

end CWE
