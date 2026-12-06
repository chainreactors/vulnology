import Vulnology.CWE.ResourceLifetime

/-! Actual memory release invocations and an independently complete approved
release contract. A pre-call guard refusal is not an invocation; a callee's
error/undefined outcome still is. Resource ids denote original lifetime
instances, not addresses. No successful free or crash is required. -/
namespace CWE

structure MemoryRelease
    (Resource : Type u) (Moment : Type v) (Pointer : Type w)
    (Allocator : Type x) (Deallocator : Type y) (Attempt : Type z) where
  history : ResourceHistory Resource Moment
  origin : Resource → Moment → Allocator → Prop
  invokes : Attempt → Resource → Moment → Pointer → Deallocator → Prop
  references : Pointer → Resource → Prop
  heap : Resource → Prop
  nonHeap : Resource → Prop
  bufferStart : Resource → Pointer → Prop
  freeRoutine : Deallocator → Prop
  paired : Allocator → Deallocator → Prop
  contract : Resource → Moment → Allocator → Attempt → Pointer → Deallocator → Prop

/-- Bind the actual origin and the actual later release invocation of the
same referenced memory instance before classifying its particular error. -/
abbrev MemoryRelease.Bound
    (m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt)
    (original : Moment) (attempt : Attempt) (resource : Resource) (allocator : Allocator)
    (current : Moment) (pointer : Pointer) (deallocator : Deallocator) : Prop :=
  m.history.inScope resource current ∧ m.origin resource original allocator ∧
    m.history.before original current ∧ m.invokes attempt resource current pointer deallocator ∧
    m.references pointer resource

end CWE
