import VulnologyTests.Assert
import VulnologyExamples.ActorWorkflowExamples

namespace VulnologyTests.Rejections.ActorWorkflowExamples

-- actor-workflow-forbidden-pause-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in ¬ImproperWorkflowEnforcement (model (step noInterruption))
) :=
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in strict_no_841

-- actor-workflow-deadline-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in ¬ImproperWorkflowEnforcement (model (step noTimeframe))
) :=
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in strict_no_841

-- actor-workflow-unfinished-prefix-omission-overclaim
expect_proof_error
example : (
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in completionCheck environment.contract (evaluate strict [.perform .identify]).physical = false
) :=
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in by rfl

-- actor-workflow-false-denial-weakness-overclaim
expect_proof_error
example : (
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in ImproperWorkflowEnforcement (model deny)
) :=
open CWE CWE.ActorWorkflowRuntime CWE.ActorWorkflowExamples in wrong_sequence_is_841

end VulnologyTests.Rejections.ActorWorkflowExamples
