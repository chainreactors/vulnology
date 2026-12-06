import Vulnology.CWE.MemoryReleaseModel

namespace VulnologyTests.Proofs.MemoryReleaseModel

theorem case_590_to_762_refinement : (
open CWE in ∀ {Resource : Type}
  {Moment : Type} {Pointer : Type} {Allocator : Type} {Deallocator : Type} {Attempt : Type}
  {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original : Moment} {attempt : Attempt},
  FreeOfNonheapMemory m original attempt →
    (∀ (resource : Resource) (allocator : Allocator) (current : Moment) (pointer : Pointer) (deallocator : Deallocator),
        m.Bound original attempt resource allocator current pointer deallocator →
          m.nonHeap resource → m.freeRoutine deallocator → ¬m.paired allocator deallocator) →
      MismatchedMemoryRelease m original attempt
) :=
@CWE.freeOfNonheap_with_incompatible_original_method_implies_mismatchedMemoryRelease

theorem case_761_to_763_refinement : (
open CWE in ∀ {Resource : Type} {Moment : Type}
  {Pointer : Type} {Allocator : Type} {Deallocator : Type} {Attempt : Type}
  {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original : Moment} {attempt : Attempt},
  FreeOfNonstartPointer m original attempt →
    (∀ (resource : Resource) (allocator : Allocator) (current : Moment) (pointer : Pointer) (deallocator : Deallocator),
        m.Bound original attempt resource allocator current pointer deallocator →
          m.contract resource original allocator attempt pointer deallocator → m.bufferStart resource pointer) →
      InvalidMemoryRelease m original attempt
) :=
@CWE.freeOfNonstart_with_same_contract_implies_invalidMemoryRelease

theorem case_762_to_763_refinement : (
open CWE in ∀ {Resource : Type}
  {Moment : Type} {Pointer : Type} {Allocator : Type} {Deallocator : Type} {Attempt : Type}
  {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {original : Moment} {attempt : Attempt},
  MismatchedMemoryRelease m original attempt →
    (∀ (resource : Resource) (allocator : Allocator) (current : Moment) (pointer : Pointer) (deallocator : Deallocator),
        m.Bound original attempt resource allocator current pointer deallocator →
          m.contract resource original allocator attempt pointer deallocator → m.paired allocator deallocator) →
      InvalidMemoryRelease m original attempt
) :=
@CWE.mismatchedMemoryRelease_with_same_contract_implies_invalidMemoryRelease

end VulnologyTests.Proofs.MemoryReleaseModel
