import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumStages.RawSealed

namespace VulnologyTests.Rejections.StorageMediumStages_RawSealed

-- storage-medium-overclaim-unknown-keys-are-known-empty
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate rawSealed).error = none
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.rawSealed_evaluate]; rfl

-- storage-medium-overclaim-recovery-failure-erases-reading
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate rawSealed).state.toOption.map (fun state => state.readings.length) = some 0
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.rawSealed_evaluate]; rfl

end VulnologyTests.Rejections.StorageMediumStages_RawSealed
