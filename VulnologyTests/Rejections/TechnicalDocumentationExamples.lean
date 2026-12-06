import VulnologyTests.Assert
import VulnologyExamples.TechnicalDocumentationExamples

namespace VulnologyTests.Rejections.TechnicalDocumentationExamples

-- 1111-absent-documentation-overclaim
expect_proof_error
example : (
CWE.IncompleteIODocumentation CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.absent
) :=
by decide

-- 1112-unknown-documentation-overclaim
expect_proof_error
example : (
CWE.IncompleteDocumentationOfProgramExecution CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.unknown
) :=
by decide

end VulnologyTests.Rejections.TechnicalDocumentationExamples
