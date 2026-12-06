import Vulnology.CWE.ResourceAllocationModel

namespace CWE.SequentialAllocation

/-- One live object in the selected group at one instant. Allocation identifies the
successful allocation operation, so two views of the same backing store do not add capacity. -/
structure ObjectExtent (Object Allocation : Type) where
  object : Object
  allocation : Allocation
  units : Nat
  deriving DecidableEq

abbrev Snapshot (Object Allocation : Type) := List (ObjectExtent Object Allocation)

def total (live : Snapshot O A) : Nat := (live.map ObjectExtent.units).sum

abbrev exceeds (live : Snapshot O A) (bound : Nat) : Prop :=
  2 ≤ live.length ∧ (live.map ObjectExtent.object).Nodup ∧
  (live.map ObjectExtent.allocation).Nodup ∧ bound < total live

end CWE.SequentialAllocation

/-- A feasible state exhibits separate allocations for the group's objects and
exceeds the group's approved memory limit in the same unit. Each list describes
one simultaneous group footprint, including only its live objects. -/
def CWE.ImproperlyControlledSequentialMemoryAllocation {State O A : Type}
    (feasible : State → Prop) (live : State → CWE.SequentialAllocation.Snapshot O A) (bound : Nat) : Prop :=
  ∃ state, feasible state ∧ CWE.SequentialAllocation.exceeds (live state) bound

namespace CWE.SequentialAllocation

theorem bounded {feasible : S → Prop} {live : S → Snapshot O A} {bound : Nat}
    (limit : ∀ s, feasible s → total (live s) ≤ bound) :
    ¬ ImproperlyControlledSequentialMemoryAllocation feasible live bound := by
  rintro ⟨s, possible, _, _, _, excess⟩
  exact (Nat.not_lt_of_ge (limit s possible)) excess

theorem at_state (live : S → Snapshot O A) (s : S) (bound : Nat) :
    ImproperlyControlledSequentialMemoryAllocation (· = s) live bound ↔ exceeds (live s) bound := by
  constructor
  · rintro ⟨_, rfl, evidence⟩
    exact evidence
  · exact fun evidence => ⟨s, rfl, evidence⟩

/-- Transfer requires a reachable allocation for the same actor and group. The
parent's permitted quantity must describe the aggregate live footprint. -/
theorem to_allocation_limit {p : AllocationRestriction S E R Actor Site D V} {live : S → Snapshot O A}
    {before after : S} {event : E} {resource : R} {actor : Actor} {site : Site} {dim : D} {bound : Nat}
    {history : List E} {candidate : V}
    (bad : exceeds (live after) bound)
    (prior : TransitionSystem.Runs p.control.protocol.step p.control.initial history before)
    (step : p.control.protocol.step before event after) (allocated : p.control.allocation before event after resource)
    (owned : p.allocatesFor before event after resource actor site)
    (limited : p.control.limited resource) (reusable : p.reusable resource)
    (inScope : p.control.protocol.inScope after resource) (required : p.required site actor resource dim bound)
    (supported : p.supported site actor resource dim candidate) (permitted : p.permits before event after dim candidate)
    (amount : p.quantity candidate dim = total (live after)) : AllocationWithoutIntendedLimits p := by
  refine ⟨history, before, event, after, resource, actor, site, dim, bound, prior, step, allocated,
    owned, limited, reusable, inScope, required, ?_⟩
  intro effective
  exact (Nat.not_lt_of_ge (amount ▸ effective.2 candidate supported permitted)) bad.2.2.2

theorem independent_limit {p : AllocationRestriction S E R Actor Site D V}
    {live : Snapshot O A} {bound : Nat} (bad : exceeds live bound)
    (unrestricted : ∀ s a r d n, ¬ p.required s a r d n) :
    exceeds live bound ∧ ¬ AllocationWithoutIntendedLimits p := by
  refine ⟨bad, ?_⟩
  rintro ⟨_, _, _, _, r, a, s, d, n, _, _, _, _, _, _, _, required, _⟩
  exact unrestricted s a r d n required

end CWE.SequentialAllocation
