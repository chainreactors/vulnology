import Vulnology.CWE.PriorLockCheck

namespace CWE

/-- At the selected resource decision, a lock can be present or absent. A
capability changes or maintains that lock state. Its holder and the intended
sphere are independently specified for that instant. -/
structure LockControl (Lock Moment Actor : Type) where
  state : Lock → Moment → Option Bool
  influences : Lock → Moment → Actor → Prop
  inSphere : Lock → Moment → Actor → Prop

def UnrestrictedExternallyAccessibleLock (m : LockControl L T A) (lock : L)
    (queries : List (LockPresenceObservation L T)) : Prop :=
  ∃ c ∈ queries, c.lock = lock ∧ m.state lock c.moment = some c.present ∧
    ∃ actor, m.influences lock c.moment actor ∧ ¬ m.inSphere lock c.moment actor

theorem LockControl.confined {m : LockControl L T A} (lock : L) (queries : List (LockPresenceObservation L T))
    (privateControl : ∀ t a, m.influences lock t a → m.inSphere lock t a) :
    ¬ UnrestrictedExternallyAccessibleLock m lock queries := by
  rintro ⟨c, _, _, _, a, capable, outside⟩
  exact outside (privateControl c.moment a capable)

/-- A resource operation can remain unavailable for as long as the influencing
actor maintains a blocking lock value. A single failed attempt says nothing
about that duration. The decision can gate on either presence or absence. -/
theorem LockControl.persistent_suppression {state : Nat → Bool} {permitted : Nat → Bool}
    {start : Nat} {admit : Bool → Bool} {value : Bool}
    (controlled : ∀ t, start ≤ t → state t = value)
    (gate : ∀ t, start ≤ t → permitted t = admit (state t))
    (blocks : admit value = false) : ∀ t, start ≤ t → permitted t = false := by
  intro t after
  rw [gate t after, controlled t after, blocks]

end CWE
