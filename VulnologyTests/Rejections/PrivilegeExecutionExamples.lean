import VulnologyTests.Assert
import VulnologyExamples.PrivilegeExecutionExamples

namespace VulnologyTests.Rejections.PrivilegeExecutionExamples

-- privilege-execution-all-grants-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeExecutionExamples in ¬ ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], 0⟩
) :=
CWE.PrivilegeExecutionExamples.repaired_excludes_unnecessary _

-- privilege-execution-riskless-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeExecutionExamples in ExecutionWithUnnecessaryPrivileges { execution allGrants with risk := fun _ _ (_ : Unit) => 0 } ⟨0, [0, 1], 0⟩
) :=
CWE.PrivilegeExecutionExamples.new_weakness

-- privilege-execution-no-operation-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeExecutionExamples in ExecutionWithUnnecessaryPrivileges (execution (fun _ => none)) ⟨0, [0, 1], 0⟩
) :=
CWE.PrivilegeExecutionExamples.new_weakness

end VulnologyTests.Rejections.PrivilegeExecutionExamples
