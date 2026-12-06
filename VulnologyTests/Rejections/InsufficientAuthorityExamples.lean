import VulnologyTests.Assert
import VulnologyExamples.InsufficientAuthorityExamples

namespace VulnologyTests.Rejections.InsufficientAuthorityExamples

-- authority-swallowed-safety-overclaim
expect_proof_error
example : (
open CWE CWE.InsufficientAuthorityExamples in ¬ ImproperInsufficientPermissionHandling (access ExceptionExamples.swallowed) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.repaired_permissions _

-- authority-wrong-response-safety-overclaim
expect_proof_error
example : (
open CWE CWE.InsufficientAuthorityExamples in ¬ ImproperInsufficientPermissionHandling (access ExceptionExamples.wrongResponse) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.repaired_permissions _

-- authority-sufficient-overclaim
expect_proof_error
example : (
open CWE CWE.InsufficientAuthorityExamples in ImproperInsufficientPermissionHandling (access ExceptionExamples.wrongResponse) { deniedRequest with canModify := true }
) :=
CWE.InsufficientAuthorityExamples.wrong_response

-- authority-ordinary-exceptional-overclaim
expect_proof_error
example : (
open CWE CWE.InsufficientAuthorityExamples in ImproperExceptionalConditionHandling ((operation ExceptionExamples.swallowed).asExceptionalHandling (fun _ => False)) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.denial_exceptional_with_binding

end VulnologyTests.Rejections.InsufficientAuthorityExamples
