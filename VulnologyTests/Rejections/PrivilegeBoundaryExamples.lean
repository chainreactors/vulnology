import VulnologyTests.Assert
import VulnologyExamples.PrivilegeBoundaryExamples

namespace VulnologyTests.Rejections.PrivilegeBoundaryExamples

-- privilege-boundary-omitted-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ PrivilegeDropBeforeHandoffFailure (handoff omitted) elevated
) :=
CWE.PrivilegeBoundaryExamples.repaired_excludes_handoff _

-- privilege-boundary-partial-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ LeastPrivilegeViolation (operationExit rootOnly) elevated
) :=
CWE.PrivilegeBoundaryExamples.repaired_excludes_exit _

-- privilege-boundary-late-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ PrivilegeDropBeforeHandoffFailure (handoff lateRestore) elevated
) :=
CWE.PrivilegeBoundaryExamples.repaired_excludes_handoff _

-- privilege-boundary-exit-requires-handoff-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with transferred := false }
) :=
CWE.PrivilegeBoundaryExamples.repaired_excludes_exit _

end VulnologyTests.Rejections.PrivilegeBoundaryExamples
