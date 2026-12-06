import Vulnology.CWE.Decision

/-! Ownership of the same target at one management/check occurrence. Entities
may be users, groups or joint owners. `allowed` and `required` are independent
reference constraints: they allow alternative owners without requiring every
allowed entity to own the resource. Exact ownership is a special case.
Absence of ownership evidence is not evidence of an empty ownership relation. -/
namespace CWE

structure OwnershipManagement (Event : Type u) (Entity : Type v) (Resource : Type w) where
  inScope : Event → Prop
  reached : Event → Prop
  target : Event → Resource
  assigned : Event → Prop
  allowed : Event → Resource → Entity → Prop
  required : Event → Resource → Entity → Prop
  mustHaveOwner : Event → Resource → Prop
  actual : Event → Resource → Entity → Prop
  verificationRequired : Event → Prop
  check : Event → Option Bool

abbrev OwnershipManagement.Proper
    (m : OwnershipManagement Event Entity Resource) (event : Event) : Prop :=
  (∀ entity, m.actual event (m.target event) entity → m.allowed event (m.target event) entity) ∧
  (∀ entity, m.required event (m.target event) entity → m.actual event (m.target event) entity) ∧
  (m.mustHaveOwner event (m.target event) → ∃ entity, m.actual event (m.target event) entity)

structure CriticalOwnership (Event : Type u) (Entity : Type v) (Resource : Type w) where
  management : OwnershipManagement Event Entity Resource
  critical : Resource → Prop

end CWE
