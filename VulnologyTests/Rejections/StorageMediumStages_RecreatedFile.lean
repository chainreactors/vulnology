import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumStages.RecreatedFile

namespace VulnologyTests.Rejections.StorageMediumStages_RecreatedFile

-- storage-medium-overclaim-recreation-reuses-old-version
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate recreatedFile).state.toOption.map (fun state => state.world.version) = some 0
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.recreatedFile_evaluate]; rfl

end VulnologyTests.Rejections.StorageMediumStages_RecreatedFile
