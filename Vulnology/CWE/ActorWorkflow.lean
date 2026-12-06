import Vulnology.Theories.TransitionSystem

/-! Actor-enforced workflows, distinct from product-performed action order.
The complete required behavior set is independent of the observed execution.
A missing required behavior matters only at an explicit obligation due point. -/
namespace CWE

structure ActorWorkflow (Context State Event Behavior : Type) where
  inScope : Context → Prop
  required : Context → Behavior → Prop
  initial : Context → State
  step : Context → State → Event → State → Prop
  sameSessionActor : Context → List Event → Prop
  sequenceSatisfied : Context → State → Prop
  completionDue : Context → State → Prop
  requiredPerformed : Context → State → Prop
  interruptionSatisfied : Context → State → Prop
  timeframeSatisfied : Context → State → Prop

variable {Context State Event Behavior : Type}

def WorkflowSatisfied (m : ActorWorkflow Context State Event Behavior) (context : Context) (state : State) : Prop :=
  m.sequenceSatisfied context state ∧
  (m.completionDue context state → m.requiredPerformed context state) ∧
  m.interruptionSatisfied context state ∧ m.timeframeSatisfied context state

/-- CWE-841: a feasible same-session, same-actor execution violates an independent
workflow with at least two required behaviors. An unfinished legal prefix is not
an omission until completion is due; forbidden interruption can violate now. -/
def ImproperWorkflowEnforcement (m : ActorWorkflow Context State Event Behavior) : Prop :=
  ∃ context events final first second,
    m.inScope context ∧ m.required context first ∧ m.required context second ∧ first ≠ second ∧
    m.sameSessionActor context events ∧
    TransitionSystem.Runs (m.step context) (m.initial context) events final ∧
    ¬ WorkflowSatisfied m context final

theorem workflow_invariant_excludes_841 {m : ActorWorkflow Context State Event Behavior}
    (initial : ∀ context, WorkflowSatisfied m context (m.initial context))
    (preserves : ∀ context before event after, m.step context before event after →
      WorkflowSatisfied m context before → WorkflowSatisfied m context after) :
    ¬ ImproperWorkflowEnforcement m := by
  rintro ⟨context,events,final,_,_,_,_,_,_,_,reached,wrong⟩
  exact wrong (TransitionSystem.invariant (preserves context) (initial context) reached)

end CWE
