import VulnologyTests.Assert
import VulnologyExamples.FunctionRiskExamples

namespace VulnologyTests.Rejections.FunctionRiskExamples

-- function-risk-inherent-potential-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in contract.PotentiallyDangerous .unbounded
) :=
CWE.FunctionExamples.bounded_potential

-- function-risk-potential-inherent-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in contract.InherentlyDangerous .bounded
) :=
CWE.FunctionExamples.unbounded_inherent

-- function-risk-safe-uses-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in contract.SafeUse .bounded ⟨1, 1⟩
) :=
CWE.FunctionExamples.bounded_safe_use (by decide)

-- function-risk-unsafe-every-call-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in (calls unchecked).UnsafeCall ⟨4, 0⟩
) :=
CWE.FunctionExamples.long_unbounded_call_unsafe

-- function-risk-safe-function-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in ¬ UseOfPotentiallyDangerousFunction (calls repaired) ⟨4, 0⟩
) :=
CWE.FunctionExamples.repaired_excludes_242 ⟨4, 0⟩

-- function-risk-repaired-242-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in UseOfInherentlyDangerousFunction (calls repaired) ⟨4, 0⟩
) :=
CWE.FunctionExamples.unchecked_is_242 ⟨4, 0⟩

-- function-risk-repaired-unsafe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in (calls repaired).UnsafeCall ⟨1, 1⟩
) :=
CWE.FunctionExamples.long_unbounded_call_unsafe

-- function-risk-no-call-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in UseOfInherentlyDangerousFunction (calls (fun _ => none)) ⟨4, 0⟩
) :=
CWE.FunctionExamples.unchecked_is_242 ⟨4, 0⟩

-- function-risk-wrong-result-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in UseOfInherentlyDangerousFunction wrongResult ⟨4, 0⟩
) :=
CWE.FunctionExamples.unchecked_is_242 ⟨4, 0⟩

-- function-risk-no-use-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in noUses.InherentlyDangerous .unbounded
) :=
CWE.FunctionExamples.unbounded_inherent

-- function-risk-vacuous-safe-use-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in noEnvironments.SafeUse .bounded ⟨2, 1⟩
) :=
CWE.FunctionExamples.bounded_safe_use (usage := ⟨2, 1⟩) (by decide)

-- function-risk-domain-transfer-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in fixedSource.InherentlyDangerous .unbounded
) :=
CWE.FunctionExamples.unbounded_inherent

-- function-risk-selected-only-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples in UseOfInherentlyDangerousFunction selectedOnly ⟨4, 0⟩
) :=
CWE.FunctionExamples.unchecked_is_242 ⟨4, 0⟩

end VulnologyTests.Rejections.FunctionRiskExamples
