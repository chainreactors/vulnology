import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.MemoryRelease

/-! CWE-763, Base, Incomplete. An actual memory release invocation violates
its complete approved release contract. The contract can cover arguments,
state and target semantics beyond any implemented Variant. -/
namespace CWE

abbrev InvalidMemoryRelease
    (m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt)
    (original : Moment) (attempt : Attempt) : Prop :=
  ∃ resource allocator current pointer deallocator,
    m.Bound original attempt resource allocator current pointer deallocator ∧
      ¬ m.contract resource original allocator attempt pointer deallocator

theorem approvedActualMemoryReleases_exclude_invalidMemoryRelease
    {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original attempt}
    (approved : ∀ resource allocator current pointer deallocator,
      m.Bound original attempt resource allocator current pointer deallocator →
      m.contract resource original allocator attempt pointer deallocator) :
    ¬ InvalidMemoryRelease m original attempt := by
  rintro ⟨resource, allocator, current, pointer, deallocator, bound, wrong⟩
  exact wrong (approved resource allocator current pointer deallocator bound)

end CWE
