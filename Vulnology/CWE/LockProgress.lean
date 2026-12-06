import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem

/-! Lock call budgets belong to an independently approved resource-use/control-
flow scope. Calls and successful acquisitions/releases are separate facts. A
weakness additionally requires the matching actual unexpected state/behavior.
Deadlock is an independent closed wait set of distinct execution participants;
a single blocked operation, self lock, or an unscheduled thread is insufficient. -/
namespace CWE

structure LockCallAccounting (Machine Event Resource Actor : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Resource → Prop
  critical : Resource → Prop
  acquireCalls : Machine → Resource → Actor → Nat
  releaseCalls : Machine → Resource → Actor → Nat
  intendedAcquires : Resource → Actor → Nat
  intendedReleases : Resource → Actor → Nat
  unexpectedAcquire : Machine → Resource → Actor → Prop
  unexpectedRelease : Machine → Resource → Actor → Prop

structure LockProgress (Machine Event Lock Actor : Type) where
  step : Machine → Event → Machine → Prop
  eventActor : Event → Actor
  progresses : Machine → Event → Machine → Prop
  operational : Machine → Prop
  inScope : Lock → Prop
  waiting : Machine → Actor → Lock → Prop
  necessary : Machine → Actor → Lock → Prop
  owns : Machine → Actor → Lock → Prop

abbrev LockProgress.CanProgress (p : LockProgress Machine Event Lock Actor)
    (state : Machine) (actor : Actor) : Prop :=
  ∃ event after, p.eventActor event = actor ∧ p.step state event after ∧ p.progresses state event after

/-- A finite closed set of distinct waiting participants, each waiting for a
necessary lock held by another participant in the set, with no enabled progress.
The finite closed dependency set contains a genuine circular wait; a scheduler's
choice not to run an available action does not satisfy the last requirement. -/
def LockProgress.Deadlocked (p : LockProgress Machine Event Lock Actor) (state : Machine) : Prop :=
  p.operational state ∧ ∃ participants : List Actor,
    participants.Nodup ∧ 2 ≤ participants.length ∧
    ∀ actor, actor ∈ participants →
      (∃ holder lock, holder ∈ participants ∧ actor ≠ holder ∧ p.inScope lock ∧
        p.waiting state actor lock ∧ p.necessary state actor lock ∧ p.owns state holder lock) ∧
      ¬ p.CanProgress state actor

end CWE
