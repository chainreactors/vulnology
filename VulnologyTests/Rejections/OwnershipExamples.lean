import VulnologyTests.Assert
import VulnologyExamples.OwnershipExamples

namespace VulnologyTests.Rejections.OwnershipExamples

-- ownership-wrong-assignment-safety-overclaim
expect_proof_error
example : (
open CWE CWE.OwnershipExamples in ¬ ImproperOwnershipManagement (ownership wrongAssignment) assignmentRequest
) :=
CWE.OwnershipExamples.repaired_excludes_282 _

-- ownership-blind-verification-safety-overclaim
expect_proof_error
example : (
open CWE CWE.OwnershipExamples in ¬ UnverifiedOwnership (critical blindlyAccept) wrongExisting
) :=
CWE.OwnershipExamples.repaired_excludes_283 _

-- ownership-missing-verification-safety-overclaim
expect_proof_error
example : (
open CWE CWE.OwnershipExamples in ¬ UnverifiedOwnership (critical unchecked) correctExisting
) :=
CWE.OwnershipExamples.repaired_excludes_283 _

end VulnologyTests.Rejections.OwnershipExamples
