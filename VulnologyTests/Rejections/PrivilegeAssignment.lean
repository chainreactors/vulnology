import VulnologyTests.Assert
import Vulnology.Mod.PrivilegeAssignment

namespace VulnologyTests.Rejections.PrivilegeAssignment

-- privilege-assignment-excess-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeAssignmentExamples in ¬ IncorrectPrivilegeAssignment (assignment excess ⟨[], []⟩) ()
) :=
CWE.PrivilegeAssignmentExamples.repaired_excludes_assignment _

-- privilege-assignment-lost-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeAssignmentExamples in ¬ IncorrectPrivilegeAssignment (assignment stripped ⟨[7], [7]⟩) ()
) :=
CWE.PrivilegeAssignmentExamples.repaired_excludes_assignment _

end VulnologyTests.Rejections.PrivilegeAssignment
