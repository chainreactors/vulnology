import VulnologyTests.Assert
import VulnologyExamples.SymbolicConstantsExamples

namespace VulnologyTests.Rejections.SymbolicConstantsExamples

-- 1106-symbolic-is-inline-overclaim
expect_proof_error
example : (
CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.namedValue] CWE.SymbolicConstants.Examples.evolving
) :=
by decide

-- 1106-unrelated-change-overclaim
expect_proof_error
example : (
CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.unrelated] CWE.SymbolicConstants.Examples.evolving
) :=
by decide

end VulnologyTests.Rejections.SymbolicConstantsExamples
