import VulnologyTests.Assert
import VulnologyExamples.StructuralConsistencyExamples

namespace VulnologyTests.Rejections.StructuralConsistencyExamples

-- structure-agreement-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model repaired) pair
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-third-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model repaired) thirdMismatch
) :=
CWE.StructuralConsistencyExamples.third_element_matters

-- structure-agreement-agrees-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model raw) correct
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-singleton-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model raw) singleton
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-duplicate-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model raw) duplicateEvidence
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-atomic-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model raw) unrelatedAtomic
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-not-required-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling notRequired pair
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-unobserved-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling unobserved pair
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

-- structure-agreement-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ ImproperInconsistentStructuralElementHandling (model raw) pair
) :=
CWE.StructuralConsistencyExamples.repaired_all_safe CWE.StructuralConsistencyExamples.pair

-- structure-agreement-partial-required-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in (model raw).mustAgree thirdMismatch [record 0 7, record 1 7]
) :=
by change [CWE.StructuralConsistencyExamples.record 0 7, CWE.StructuralConsistencyExamples.record 1 7] = CWE.StructuralConsistencyExamples.participants CWE.StructuralConsistencyExamples.thirdMismatch; decide

end VulnologyTests.Rejections.StructuralConsistencyExamples
