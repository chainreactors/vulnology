import VulnologyTests.Assert
import VulnologyExamples.IterationExamples

namespace VulnologyTests.Rejections.IterationExamples

-- iteration-all-recursion-is-674-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in UncontrolledRecursion (recursionModel (.recursion .checked) 1) 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in finite_recursion_674

-- iteration-finite-exhaustion-is-835-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in LoopWithUnreachableExit (loopModel (.loop .decreasing) 1) 2
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in stationary_loop_835 1 2 (by decide)

-- iteration-one-endless-branch-is-unreachable-exit-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in LoopWithUnreachableExit alternativeExit ()
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in alternative_endless_path

-- iteration-unscheduled-is-infinite-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in LoopWithUnreachableExit unscheduled ()
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in alternative_endless_path

-- iteration-835-is-674-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in UncontrolledRecursion (recursionModel (.loop .stationary) 1) 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in stationary_recursion_674 1

-- iteration-674-is-835-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in LoopWithUnreachableExit (loopModel (.recursion .stationary) 1) 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in stationary_loop_835 1 1 (by decide)

-- iteration-exhaustion-is-return-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in value (evaluate (.loop .stationary) (request 1 1 3)) = some 3
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in by rfl

-- iteration-checked-error-erases-stack-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .checked) (request 2 1 6) = .ran ⟨⟨.descend 1,[]⟩,[],some (.depthLimit 2 1)⟩
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in by rfl

-- iteration-depth-check-can-return-legal-request-without-execution-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in evaluate (.recursion .checked) (request 1 1 4) = .constant 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in by rfl

-- iteration-low-budget-legitimate-request-is-success-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in value (evaluate (.recursion .checked) (request 2 2 1)) = some 2
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in by rfl

-- iteration-674-ambient-excess-alone-is-recursive-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in UncontrolledRecursion ambientExcessLoop 1
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in preexisting_excess_recursion_674 1 [(),()] (by decide)

-- iteration-674-zero-allocation-is-new-recursive-consumption-overclaim
expect_proof_error
example : (
open CWE CWE.IterationRuntime CWE.IterationExamples in UncontrolledRecursion reusedFrame ()
) :=
open CWE CWE.IterationRuntime CWE.IterationExamples in preexisting_excess_recursion_674 1 [(),()] (by decide)

end VulnologyTests.Rejections.IterationExamples
