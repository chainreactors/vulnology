import Vulnology.CWE.StorageMediumStages.RegistryEscape

namespace VulnologyTests.Proofs.StorageMediumStages_RegistryEscape

theorem storage_medium_runtime_registry_alias_escape_is_rejected_with_prior_binding_retained : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate registryEscape).error = some .registryEscape ∧
    (evaluate registryEscape).state.toOption.map (fun state => state.world.version) = some 1
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.registryEscape_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_RegistryEscape
