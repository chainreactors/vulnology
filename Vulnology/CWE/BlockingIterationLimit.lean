import Vulnology.CWE.BlockingContext
import Vulnology.CWE.IterationLimitsModel

namespace CWE.NonblockingContext

def iterationLimit (m : NonblockingContext S E C B) (initial : C → S) (counted : E → Bool)
    (allowance : C → Nat) : IterationLimit C S E :=
  ⟨m.usesNonblockingModel, initial, fun _ => m.step, counted, allowance⟩

theorem blocking_poll_exceeds_limit {m : NonblockingContext S E C B} {context}
    (initial : C → S) (counted : E → Bool) (allowance : C → Nat) (poll : B → E)
    (repeats : ∀ code before event after, m.invokedOnLoop context code before event after →
      m.canBlock context code before event after → m.step after (poll code) after ∧ counted (poll code) = true)
    (blocked : BlockingCodeInNonblockingContext m context (initial context)) :
    ExcessiveIteration (m.iterationLimit initial counted allowance) context := by
  obtain ⟨scope, _, code, history, before, event, after, _, reached, step, invoked, wait⟩ := blocked
  obtain ⟨again, charged⟩ := repeats code before event after invoked wait
  have visits (n : Nat) : ∃ events, TransitionSystem.Runs m.step (initial context) events after ∧
      n ≤ events.countP counted := by
    induction n with
    | zero => exact ⟨history ++ [event], reached.snoc step, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨events, actual, number⟩ := ih
      exact ⟨events ++ [poll code], actual.snoc again, by simpa [charged] using Nat.succ_le_succ number⟩
  obtain ⟨events, actual, over⟩ := visits (allowance context + 1)
  exact ⟨scope, events, after, actual, over⟩

end CWE.NonblockingContext
