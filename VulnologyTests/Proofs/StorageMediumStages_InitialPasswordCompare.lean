import Vulnology.CWE.StorageMediumStages.InitialPasswordCompare

namespace VulnologyTests.Proofs.StorageMediumStages_InitialPasswordCompare

theorem storage_medium_runtime_initial_setting_is_actually_comparable_without_a_change : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate initialPasswordCompare).state.toOption.map
      (fun state => state.comparisons.map Comparison.matched) = some [true]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.initialPasswordCompare_evaluate]
  exact rfl

end VulnologyTests.Proofs.StorageMediumStages_InitialPasswordCompare
