import VulnologyTests.Assert
import VulnologyExamples.StructuralCardinalityExamples

namespace VulnologyTests.Rejections.StructuralCardinalityExamples

-- 1048-reject-counting-reference-sites
expect_proof_error
example : (
CWE.CallableWithExcessiveOutwardReferences CWE.StructuralCardinalityExamples.references 2
) :=
by decide

-- 1089-reject-index-equality-as-excess
expect_proof_error
example : (
CWE.LargeDataTableWithExcessiveIndices CWE.StructuralCardinalityExamples.atIndexLimit CWE.StructuralCardinalityExamples.thresholds
) :=
by decide

end VulnologyTests.Rejections.StructuralCardinalityExamples
