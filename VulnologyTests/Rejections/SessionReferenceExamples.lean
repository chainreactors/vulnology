import VulnologyTests.Assert
import VulnologyExamples.SessionReferenceExamples

namespace VulnologyTests.Rejections.SessionReferenceExamples

-- 384-fixation-implies-every-resource-sphere
expect_proof_error
example : (
open CWE in open SessionFixationExamples in ExternallyControlledReferenceToAnotherSphere (vulnerableModel.reference (fun _ _ => True)) .use
) :=
CWE.SessionFixationExamples.resource_scope_changes_verdict.2.1

end VulnologyTests.Rejections.SessionReferenceExamples
