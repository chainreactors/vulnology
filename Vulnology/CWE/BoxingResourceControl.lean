import Vulnology.CWE.BoxingComparison
import Vulnology.CWE.ResourceAllocationModel

namespace CWE.Boxing

structure Charge (State Event Resource : Type) where
  history : List Event
  before : State
  event : Event
  after : State
  resource : Resource

/-- An independent resource policy must identify the charged event and establish
that control was lost at that very event. An avoidable boxing cost alone supplies neither. -/
theorem observed_uncontrolled_charge (m : BoxedOperation O (Charge S E R))
    (c : LimitedResourceControl S E R) (a : O)
    (observed : ∀ w, m.feasible w a →
      TransitionSystem.Runs c.protocol.step c.initial w.history w.before ∧ c.protocol.step w.before w.event w.after ∧
      (c.allocation w.before w.event w.after w.resource ∨ c.maintenance w.before w.event w.after w.resource))
    (policy : ∀ w b, m.Saving w a b → c.limited w.resource ∧ c.protocol.inScope w.after w.resource ∧
      ¬ c.protocol.controlled w.after w.resource)
    (bad : IncorrectUseOfBoxingForPerformanceCriticalOperations m a) : ImproperLimitedResourceControl c := by
  obtain ⟨_, _, w, b, saving⟩ := bad
  obtain ⟨prior, step, charge⟩ := observed w saving.1
  exact ⟨w.history, w.before, w.event, w.after, w.resource, prior, step, charge, policy w b saving⟩

/-- Even an actual charge of a limited resource can remain fully controlled. -/
def controlledCharge : LimitedResourceControl Unit Unit Unit where
  protocol := ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True⟩
  initial := ()
  limited _ := True
  allocation _ _ _ _ := True
  maintenance _ _ _ _ := False

theorem saving_with_control :
    (Comparison.mk true true 2 0).meaning ∧ ¬ ImproperLimitedResourceControl controlledCharge := by
  refine ⟨(Comparison.correct _).mp rfl, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, lost⟩
  exact lost trivial

end CWE.Boxing
