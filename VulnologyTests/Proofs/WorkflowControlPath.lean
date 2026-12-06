import Vulnology.CWE.WorkflowControlPath

namespace VulnologyTests.Proofs.WorkflowControlPath

theorem case_841_to_691_sequence_failure_on_the_same_actor_execution : (
open CWE CWE.ActorWorkflow in ∀ {C S E B : Type} [DecidableEq B] {m : ActorWorkflow C S E B}
    (stages : S → List B) (required : C → List B),
  (∀ c events final, m.sameSessionActor c events → TransitionSystem.Runs (m.step c) (m.initial c) events final →
    (stages final).isPrefixOf (required c) = true → m.sequenceSatisfied c final) →
  (∀ c events final, m.sameSessionActor c events → TransitionSystem.Runs (m.step c) (m.initial c) events final →
    (m.completionDue c final → m.requiredPerformed c final) ∧ m.interruptionSatisfied c final ∧ m.timeframeSatisfied c final) →
  ImproperWorkflowEnforcement m → ∃ c events final, m.inScope c ∧ m.sameSessionActor c events ∧
    TransitionSystem.Runs (m.step c) (m.initial c) events final ∧
    InsufficientControlFlowManagement (observedStages c (stages final) (required c)) ()
) :=
@CWE.ActorWorkflow.invalid_sequence_on_actor_path

end VulnologyTests.Proofs.WorkflowControlPath
