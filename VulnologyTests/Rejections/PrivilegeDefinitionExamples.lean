import VulnologyTests.Assert
import VulnologyExamples.PrivilegeDefinitionExamples

namespace VulnologyTests.Rejections.PrivilegeDefinitionExamples

-- privilege-definition-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ¬ UnsafePrivilegeDefinition (definition unsafeSingle) 0
) :=
CWE.PrivilegeDefinitionExamples.repaired_excludes_unsafe 0

-- privilege-chain-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ¬ PrivilegeChaining (definition unsafePair) 0
) :=
CWE.PrivilegeDefinitionExamples.repaired_excludes_chaining 0

-- privilege-chain-as-single-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in UnsafePrivilegeDefinition (definition unsafePair) 0
) :=
CWE.PrivilegeDefinitionExamples.unsafe_single_right

-- privilege-single-as-chain-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in PrivilegeChaining (definition unsafeSingle) 0
) :=
CWE.PrivilegeDefinitionExamples.unsafe_combination

end VulnologyTests.Rejections.PrivilegeDefinitionExamples
