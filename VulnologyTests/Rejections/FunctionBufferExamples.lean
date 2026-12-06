import VulnologyTests.Assert
import VulnologyExamples.FunctionBufferExamples

namespace VulnologyTests.Rejections.FunctionBufferExamples

-- function-risk-bounds-repair-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples CWE.FunctionBufferExamples in ImproperBufferBounds (accesses (execute repaired)) ⟨1, 1⟩
) :=
CWE.FunctionBufferExamples.unbounded_overflow

-- function-risk-bounds-short-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionExamples CWE.FunctionBufferExamples in ImproperBufferBounds (accesses (execute unchecked)) ⟨4, 0⟩
) :=
CWE.FunctionBufferExamples.unbounded_overflow

end VulnologyTests.Rejections.FunctionBufferExamples
