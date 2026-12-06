import VulnologyTests.Assert
import VulnologyExamples.MessageIntegrityExamples

namespace VulnologyTests.Rejections.MessageIntegrityExamples

-- integrity-comparison-correct-denial-overclaim
expect_proof_error
example : (
open CWE CWE.IntegrityExamples in ImproperIntegrityCheckValueValidation (receiver False (some false)) ()
) :=
CWE.IntegrityExamples.comparison_errors.1

end VulnologyTests.Rejections.MessageIntegrityExamples
