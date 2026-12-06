import Vulnology.Theories.TransitionSystem

/-! State-bearing execution histories preserve one exact path. Membership and
ordering locate events on that path; they do not establish feasibility without
Valid. This representation adds no scheduler or new execution relation. -/
namespace TransitionSystem.History

structure Move (State Event : Type) where
  before : State
  event : Event
  after : State
  deriving DecidableEq

inductive Valid {State Event : Type} (step : State → Event → State → Prop) :
    State → List (Move State Event) → State → Prop where
  | nil (state) : Valid step state [] state
  | cons {before event after rest final}
      (move : step before event after) (tail : Valid step after rest final) :
      Valid step before (⟨before, event, after⟩ :: rest) final

theorem to_runs {State Event : Type} {step : State → Event → State → Prop}
    {before history after} (valid : Valid step before history after) :
    TransitionSystem.Runs step before (history.map Move.event) after := by
  induction valid with
  | nil state => exact .nil state
  | cons move _ ih => exact .cons move ih

def record {State Event : Type} (advance : State → Event → State) :
    List Event → State → List (Move State Event)
  | [], _ => []
  | event :: events, state =>
    let after := advance state event
    ⟨state, event, after⟩ :: record advance events after

theorem record_valid {State Event : Type} (advance : State → Event → State) (events state) :
    Valid (fun before event after => after = advance before event) state (record advance events state)
      (events.foldl advance state) := by
  induction events generalizing state with
  | nil => exact .nil _
  | cons event events ih => exact .cons rfl (ih _)

end TransitionSystem.History
