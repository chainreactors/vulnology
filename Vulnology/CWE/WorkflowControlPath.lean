import Vulnology.CWE.ActorWorkflow
import Vulnology.Theories.ObservedBehavior
import Vulnology.CWE.CWE691ControlFlowManagement

namespace CWE.ActorWorkflow

def observedStages [DecidableEq B] (context : C) (stages required : List B) : ControlFlow.Model Unit C Unit B :=
  SpecifiedBehavior.observed context () stages (fun path => path.isPrefixOf required = true)

theorem invalid_sequence_on_actor_path {C S E B : Type} [DecidableEq B] {m : ActorWorkflow C S E B}
    (stages : S → List B) (required : C → List B)
    (sequence : ∀ c events final, m.sameSessionActor c events →
      TransitionSystem.Runs (m.step c) (m.initial c) events final →
      (stages final).isPrefixOf (required c) = true → m.sequenceSatisfied c final)
    (otherChecks : ∀ c events final, m.sameSessionActor c events →
      TransitionSystem.Runs (m.step c) (m.initial c) events final →
      (m.completionDue c final → m.requiredPerformed c final) ∧ m.interruptionSatisfied c final ∧ m.timeframeSatisfied c final)
    (incorrect : ImproperWorkflowEnforcement m) :
    ∃ c events final, m.inScope c ∧ m.sameSessionActor c events ∧
      TransitionSystem.Runs (m.step c) (m.initial c) events final ∧
      InsufficientControlFlowManagement (observedStages c (stages final) (required c)) () := by
  obtain ⟨c, events, final, _, _, scope, _, _, _, sameActor, actual, wrong⟩ := incorrect
  refine ⟨c, events, final, scope, sameActor, actual, (SpecifiedBehavior.observed_violation_iff _ _ _ _).mpr ?_⟩
  exact fun allowed => wrong ⟨sequence c events final sameActor actual allowed, otherChecks c events final sameActor actual⟩

end CWE.ActorWorkflow
