import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumStages.ZeroBudgetImage

namespace VulnologyTests.Rejections.StorageMediumStages_ZeroBudgetImage

-- storage-medium-overclaim-budget-failure-is-success
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate zeroBudgetImage).error = none
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by rw [StorageMediumStages.zeroBudgetImage_evaluate]; rfl

end VulnologyTests.Rejections.StorageMediumStages_ZeroBudgetImage
