import VulnologyTests.Assert
import VulnologyExamples.IterationLimitsExamples

namespace VulnologyTests.Rejections.IterationLimitsExamples

-- iteration-limits-finite-overlimit-is-safe-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ¬ ExcessiveIteration (model false 1) 2
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in by intro safe; exact safe

-- iteration-limits-finite-overlimit-is-infinite-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in LoopWithUnreachableExit (loopModel (.loop .decreasing) 1) 2
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in finite_excess_is_not_infinite

-- iteration-limits-exhaustion-is-success-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in unbounded (request 2 1 1) = .executed (.ran completedTwo)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in by rfl

-- iteration-limits-unknown-allowance-is-zero-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in evaluate ⟨89,some 1,none,some 3⟩ = evaluate (request 1 0 3)
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in by rfl

-- iteration-limits-return-is-an-iteration-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in ([.returned 0] : List Event).countP counted = 1
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in by rfl

-- iteration-limits-reject-discards-audit-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in execute evaluate (request 2 1 3) [⟨1,.rejected .missingInput⟩] = (.rejected (.iterationLimit 2 1),[⟨89,.rejected (.iterationLimit 2 1)⟩])
) :=
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in open CWE.IterationRuntime (Request Event Run loopModel) in by rfl

-- iteration-limits-bounded-prefix-overclaim
expect_proof_error
example : (
open CWE CWE.IterationLimitsRuntime CWE.IterationLimitsExamples in ExcessiveIteration (model true 1) 2
) :=
CWE.IterationLimitsExamples.finite_excess

end VulnologyTests.Rejections.IterationLimitsExamples
