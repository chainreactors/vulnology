import Vulnology.CWE.BlockingIterationLimit

namespace VulnologyTests.Proofs.BlockingIterationLimit

theorem case_1322_to_834_repeatable_counted_poll_on_the_blocked_loop : (
open CWE in ∀ {S E C B : Type} {m : NonblockingContext S E C B} {context}
    (initial : C → S) (counted : E → Bool) (allowance : C → Nat) (poll : B → E),
  (∀ code before event after, m.invokedOnLoop context code before event after →
    m.canBlock context code before event after → m.step after (poll code) after ∧ counted (poll code) = true) →
  BlockingCodeInNonblockingContext m context (initial context) → ExcessiveIteration (m.iterationLimit initial counted allowance) context
) :=
@CWE.NonblockingContext.blocking_poll_exceeds_limit

theorem case_1322_parking_a_thread_does_not_execute_poll_iterations : (
open CWE in
  let park : NonblockingContext Bool Bool Unit Unit := {
    step := fun before poll after => before = false ∧ poll = false ∧ after = true,
    usesNonblockingModel := fun _ => True, reliesOnSingleThread := fun _ => True, containsCode := fun _ _ => True,
    invokedOnLoop := fun _ _ before _ _ => before = false, canBlock := fun _ _ _ _ after => after = true }
  BlockingCodeInNonblockingContext park () false ∧ ¬ ExcessiveIteration (park.iterationLimit (fun _ => false) id (fun _ => 0)) ()
) :=
open CWE in by
  constructor
  · exact ⟨trivial, trivial, (), [], false, false, true, trivial, .nil _, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · apply boundedIterations_exclude_excess
    intro events final actual
    cases actual with
    | nil => decide
    | cons move rest =>
      obtain ⟨_, rfl, rfl⟩ := move
      cases rest with
      | nil => decide
      | cons impossible _ => cases impossible.1

end VulnologyTests.Proofs.BlockingIterationLimit
