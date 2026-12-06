import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumStages.DataImage

namespace VulnologyTests.Rejections.StorageMediumStages_DataImage

-- storage-medium-overclaim-data-is-runnable-source
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate dataImage).error = none
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.dataImage_evaluate]; rfl

end VulnologyTests.Rejections.StorageMediumStages_DataImage
