import Vulnology.CWE.ExternalLockControl

namespace VulnologyTests.Proofs.ExternalLockControl

theorem case_412_confined_capability : (
open CWE CWE.LockControl in ∀ {L T A : Type} {m : LockControl L T A} (lock : L) (q : List (LockPresenceObservation L T)), (∀ t a, m.influences lock t a → m.inSphere lock t a) → ¬ UnrestrictedExternallyAccessibleLock m lock q
) :=
@CWE.LockControl.confined

theorem case_412_sustained_blocking_state : (
open CWE CWE.LockControl in ∀ {state permitted : Nat → Bool} {start : Nat} {admit : Bool → Bool} {value : Bool}, (∀ t, start ≤ t → state t = value) → (∀ t, start ≤ t → permitted t = admit (state t)) → admit value = false → ∀ t, start ≤ t → permitted t = false
) :=
@CWE.LockControl.persistent_suppression

end VulnologyTests.Proofs.ExternalLockControl
