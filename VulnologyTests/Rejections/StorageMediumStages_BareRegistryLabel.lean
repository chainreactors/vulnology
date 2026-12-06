import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumStages.BareRegistryLabel

namespace VulnologyTests.Rejections.StorageMediumStages_BareRegistryLabel

-- storage-medium-overclaim-root-label-is-managed-registry-value
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate bareRegistryLabel).error = none
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.bareRegistryLabel_evaluate]; rfl

end VulnologyTests.Rejections.StorageMediumStages_BareRegistryLabel
