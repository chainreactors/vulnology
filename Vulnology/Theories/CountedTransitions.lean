import Vulnology.Theories.TransitionSystem

/-! Count selected actual transitions independently of trace length. Additive
potential accounting composes over arbitrary finite executions, including
zero-cost administrative, error-free return and continuation steps. -/
namespace TransitionSystem

theorem counted_runs_conserve_potential {State Event : Type}
    {step : State → Event → State → Prop} (counted : Event → Bool) (rank : State → Nat)
    (conserves : ∀ before event after, step before event after →
      (if counted event then 1 else 0) + rank after = rank before)
    {before events after} (actual : Runs step before events after) :
    events.countP counted + rank after = rank before := by
  induction actual with
  | nil => simp
  | @cons before next final event events move rest ih =>
      have law := conserves before event next move
      simp only [List.countP_cons]
      omega

end TransitionSystem
