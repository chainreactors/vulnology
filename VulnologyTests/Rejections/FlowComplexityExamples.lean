import VulnologyTests.Assert
import VulnologyExamples.FlowComplexityExamples

namespace VulnologyTests.Rejections.FlowComplexityExamples

-- 1124-reject-counting-siblings-as-nesting
expect_proof_error
example : (
CWE.ExcessivelyDeepNesting CWE.FlowComplexityExamples.siblings 1
) :=
by decide

-- 1121-reject-parallel-arcs-as-one
expect_proof_error
example : (
¬ CWE.ExcessiveMcCabeCyclomaticComplexity CWE.FlowComplexityExamples.parallel 1
) :=
by decide

end VulnologyTests.Rejections.FlowComplexityExamples
