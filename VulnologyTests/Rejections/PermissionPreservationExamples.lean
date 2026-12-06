import VulnologyTests.Assert
import VulnologyExamples.PermissionPreservationExamples

namespace VulnologyTests.Rejections.PermissionPreservationExamples

-- permission-raw-preservation-overclaim
expect_proof_error
example : (
open CWE CWE.PermissionProtocol CWE.PermissionPreservationExamples in ¬ ImproperPermissionPreservation (preservation rawCopy) remapRequest
) :=
CWE.PermissionPreservationExamples.repaired_excludes_281 _

end VulnologyTests.Rejections.PermissionPreservationExamples
