import VulnologyTests.Assert
import VulnologyExamples.PermissionAssignmentExamples

namespace VulnologyTests.Rejections.PermissionAssignmentExamples

-- permission-world-write-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ IncorrectDefaultPermissions (installation worldWritable) installationRequest
) :=
CWE.PermissionExamples.repaired_excludes_276 _

-- permission-inheritance-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecureInheritedPermissions (inheritance inherited) installationRequest
) :=
CWE.PermissionExamples.repaired_excludes_277 _

-- permission-unaware-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecurePreservedInheritedPermissions (inheritance inherited) installationRequest
) :=
CWE.PermissionExamples.repaired_excludes_278 _

end VulnologyTests.Rejections.PermissionAssignmentExamples
