import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumStages.UnknownNative

namespace VulnologyTests.Rejections.StorageMediumStages_UnknownNative

-- storage-medium-overclaim-unknown-native-is-absence
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate unknownNative).error = none
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.unknownNative_evaluate]; rfl

end VulnologyTests.Rejections.StorageMediumStages_UnknownNative
