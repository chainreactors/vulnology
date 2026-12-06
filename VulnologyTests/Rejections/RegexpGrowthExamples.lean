import VulnologyTests.Assert
import VulnologyExamples.RegexpGrowthExamples

namespace VulnologyTests.Rejections.RegexpGrowthExamples

-- 407-private-as-exposed-reject
expect_proof_error
example : (
open CWE in InefficientAlgorithmicComplexity ((RegexEvaluation.afterPrefix 5).matchingWork () ()) .linear (RegexEvaluation.selectedSize 5 5)
) :=
CWE.RegexEvaluation.exposed_growth 5

end VulnologyTests.Rejections.RegexpGrowthExamples
