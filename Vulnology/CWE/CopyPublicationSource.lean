import Vulnology.CWE.CopyPublication
import Vulnology.Theories.CheckedInput

namespace CWE.CopyPublication

inductive ReviewError where
  | missingStart | missingObservation | missingCompletion | missingRestriction | inconsistentCopyTimes
  deriving DecidableEq, Repr

/-- A logical event index names a transition, not an elapsed duration.
A positive time ordering alone has no access or modification evidence. -/
def reviewTiming (start observed finish restricted : Option Nat) : Except ReviewError Bool := do
  let a ← CheckedInput.require .missingStart start
  let t ← CheckedInput.require .missingObservation observed
  let b ← CheckedInput.require .missingCompletion finish
  let p ← CheckedInput.require .missingRestriction restricted
  if b < a then throw .inconsistentCopyTimes
  return decide (DelayedAt a t b p)

theorem timing_agrees (a t b p : Nat) (ordered : a ≤ b) :
    reviewTiming (some a) (some t) (some b) (some p) = .ok true ↔ DelayedAt a t b p := by
  simp [reviewTiming, Nat.not_lt.mpr ordered, CheckedInput.require, Bind.bind, Except.bind, pure, Except.pure]

end CWE.CopyPublication
