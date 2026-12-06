import Vulnology.CWE.RaceExecution
import Vulnology.Theories.ExecutionHistory

/-! Reconstruct the exact consumed path of the existing first-error executor.
This adds proofs and a pure event-prefix projection, never another scheduler.
The failing event is consumed; an already failed initial state consumes none. -/
namespace CWE.RaceExecution

def consumedEvents {State Event Error : Type} (events : List Event)
    (actual : Output State Event Error) : List Event :=
  events.take (events.length - actual.remaining.length)

theorem execute_eq_foldl {State Event : Type} (advance : State → Event → State)
    (events : List Event) (initialState : State) :
    execute advance events initialState = events.foldl advance initialState := by
  induction events generalizing initialState with
  | nil => rfl
  | cons event events ih => simpa only [execute, List.foldl] using ih (advance initialState event)

theorem record_execute_valid {State Event : Type} (advance : State → Event → State)
    (events : List Event) (initialState : State) :
    TransitionSystem.History.Valid (Step advance) initialState
      (TransitionSystem.History.record advance events initialState) (execute advance events initialState) := by
  rw [execute_eq_foldl]
  exact TransitionSystem.History.record_valid advance events initialState

/-- The returned suffix belongs to this exact input. This fact is needed before
using length subtraction to recover a consumed prefix. -/
theorem perform_decomposition {State Event Error : Type} (advance : State → Event → State)
    (failure : State → Option Error) (events : List Event) (initialState : State) :
    ∃ consumed, events = consumed ++ (perform advance failure events initialState).remaining ∧
      execute advance consumed initialState = (perform advance failure events initialState).state := by
  induction events generalizing initialState with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons event events ih =>
    cases beforeFailure : failure initialState with
    | some reason =>
      refine ⟨[], ?_, ?_⟩ <;> simp only [perform, beforeFailure, List.nil_append, execute]
    | none =>
      cases afterFailure : failure (advance initialState event) with
      | some reason =>
        refine ⟨[event], ?_, ?_⟩ <;> simp only [perform, beforeFailure, afterFailure, List.cons_append, List.nil_append, execute]
      | none =>
        rcases ih (advance initialState event) with ⟨consumed, joined, final⟩
        refine ⟨event :: consumed, ?_, ?_⟩
        · simpa only [perform, beforeFailure, afterFailure, List.cons_append] using congrArg (List.cons event) joined
        · simpa only [perform, beforeFailure, afterFailure, execute] using final

theorem take_consumed_prefix {Event : Type} {events consumed remaining : List Event}
    (joined : events = consumed ++ remaining) :
    events.take (events.length - remaining.length) = consumed := by
  rw [joined]
  simp

theorem perform_consumed_split {State Event Error : Type} (advance : State → Event → State)
    (failure : State → Option Error) (events : List Event) (initialState : State) :
    events = consumedEvents events (perform advance failure events initialState) ++
      (perform advance failure events initialState).remaining := by
  rcases perform_decomposition advance failure events initialState with ⟨consumed, joined, _⟩
  have same := take_consumed_prefix joined
  change events = events.take (events.length - (perform advance failure events initialState).remaining.length) ++ _
  rw [same]
  exact joined

theorem perform_consumed_valid {State Event Error : Type} (advance : State → Event → State)
    (failure : State → Option Error) (events : List Event) (initialState : State) :
    TransitionSystem.History.Valid (Step advance) initialState
      (TransitionSystem.History.record advance (consumedEvents events (perform advance failure events initialState)) initialState)
      (perform advance failure events initialState).state := by
  rcases perform_decomposition advance failure events initialState with ⟨consumed, joined, final⟩
  have same := take_consumed_prefix joined
  change TransitionSystem.History.Valid (Step advance) initialState
    (TransitionSystem.History.record advance
      (events.take (events.length - (perform advance failure events initialState).remaining.length)) initialState)
    (perform advance failure events initialState).state
  rw [same, ← final]
  exact record_execute_valid advance consumed initialState

end CWE.RaceExecution
