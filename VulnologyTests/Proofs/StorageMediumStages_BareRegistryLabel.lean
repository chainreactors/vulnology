import Vulnology.CWE.StorageMediumStages.BareRegistryLabel

namespace VulnologyTests.Proofs.StorageMediumStages_BareRegistryLabel

theorem storage_medium_runtime_registry_root_label_does_not_manufacture_a_managed_value : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate bareRegistryLabel).error = some .notRegistryValue
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.bareRegistryLabel_evaluate]
  exact rfl

end VulnologyTests.Proofs.StorageMediumStages_BareRegistryLabel
