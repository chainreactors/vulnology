import VulnologyExamples.ActorWorkflowExamples
import Vulnology.CWE.WorkflowControlPath

namespace VulnologyTests.Proofs.ActorWorkflowExamples__WorkflowControlPath

theorem case_841_approval_before_identification_exceeds_the_approved_stage_prefix : (
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in
  ImproperWorkflowEnforcement (model (step noSequence)) ∧ InsufficientControlFlowManagement
    (ActorWorkflow.observedStages environment (stages (evaluate noSequence reversed).physical) (plan environment.contract.order)) ()
) :=
open CWE.ActorWorkflowExamples in by
  exact ⟨wrong_sequence_is_841, (SpecifiedBehavior.observed_violation_iff _ _ _ _).mpr (by decide)⟩

theorem case_841_deadline_missed_on_the_permitted_stage_prefix : (
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in
  ImproperWorkflowEnforcement (model (step noTimeframe)) ∧ ¬ InsufficientControlFlowManagement
    (ActorWorkflow.observedStages environment (stages (evaluate noTimeframe late).physical) (plan environment.contract.order)) ()
) :=
open CWE.ActorWorkflowExamples in by
  exact ⟨late_behavior_is_841, fun failure => (SpecifiedBehavior.observed_violation_iff _ _ _ _).mp failure rfl⟩

end VulnologyTests.Proofs.ActorWorkflowExamples__WorkflowControlPath
