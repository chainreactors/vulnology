import VulnologyTests.Assert
import VulnologyExamples.BranchingExamples

namespace VulnologyTests.Rejections.BranchingExamples

-- 1075-reject-existence-from-empty-inventory
expect_proof_error
example : (
CWE.UnconditionalControlTransferOutsideBranchingStructure CWE.BranchingExamples.empty
) :=
by decide

-- 1119-reject-equality-as-excess
expect_proof_error
example : (
CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.mixed 2
) :=
by decide

end VulnologyTests.Rejections.BranchingExamples
