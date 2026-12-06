import VulnologyTests.Assert
import VulnologyExamples.PrivilegeDropExamples

namespace VulnologyTests.Rejections.PrivilegeDropExamples

-- drop-state-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeDropExamples in (drops administratorOnly).Succeeded ⟨true, ⟨false, true⟩⟩
) :=
CWE.PrivilegeDropExamples.supplementary_privilege_not_success

-- drop-incorrect-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeDropExamples in ¬ ImproperPrivilegeDropCheck (drops administratorOnly) ⟨true, ⟨false, true⟩⟩
) :=
CWE.PrivilegeDropExamples.supplementary_privilege_retained

-- drop-success-proves-check-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeDropExamples in ¬ ImproperPrivilegeDropCheck (drops unchecked) ⟨true, ⟨false, false⟩⟩
) :=
CWE.PrivilegeDropExamples.unchecked_success_still_defective

-- drop-no-attempt-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeDropExamples in ImproperPrivilegeDropCheck (drops unchecked) ⟨false, ⟨true, true⟩⟩
) :=
CWE.PrivilegeDropExamples.no_attempt_no_check_defect ⟨true, true⟩

end VulnologyTests.Rejections.PrivilegeDropExamples
