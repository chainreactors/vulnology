import Vulnology.Theories.TransitionSystem

/-! Extend a real finite execution with one actual final step. This is a
domain-neutral history operation; submission order supplies no dependency. -/
namespace TransitionSystem

theorem Runs.snoc {State Event : Type} {step : State → Event → State → Prop}
    {start before after : State} {trace : List Event} {event : Event}
    (history : Runs step start trace before) (last : step before event after) :
    Runs step start (trace ++ [event]) after := by
  induction history with
  | nil => exact .cons last (.nil _)
  | cons move _ ih => exact .cons move (ih last)

end TransitionSystem
