import Vulnology.Theories.TransitionSystem

/-! Shared deterministic trace interpretation for the bounded check/use and
security-switch languages. This is independent of any CWE predicate. Existing
synchronization schedules continue to use their original interpreter. -/
namespace CWE.RaceExecution

abbrev Step {State Event : Type} (advance : State → Event → State) : State → Event → State → Prop :=
  fun before event after => after = advance before event

def execute {State Event : Type} (advance : State → Event → State) : List Event → State → State
  | [], state => state
  | event :: events, state => execute advance events (advance state event)

theorem execute_runs {State Event : Type} (advance : State → Event → State) (events state) :
    TransitionSystem.Runs (Step advance) state events (execute advance events state) := by
  induction events generalizing state with
  | nil => exact .nil _
  | cons event events ih => exact .cons rfl (ih _)

structure Output (State Event Error : Type) where
  state : State
  error : Option Error
  remaining : List Event
  deriving DecidableEq

/-- The failing step's exact partial state is returned. remaining contains
the unexecuted suffix, and every previous audit/trace stays in State. -/
def perform {State Event Error : Type} (advance : State → Event → State)
    (failure : State → Option Error) : List Event → State → Output State Event Error
  | [], state => ⟨state, failure state, []⟩
  | event :: events, state =>
    match failure state with
    | some reason => ⟨state, some reason, event :: events⟩
    | none =>
      let after := advance state event
      match failure after with
      | some reason => ⟨after, some reason, events⟩
      | none => perform advance failure events after

end CWE.RaceExecution
