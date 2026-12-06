import Vulnology.CWE.StorageMediumStages.RegistrySetRead

namespace VulnologyTests.Proofs.StorageMediumStages_RegistrySetRead

theorem storage_medium_runtime_registry_facade_really_sets_and_reads_actual_alias_target : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate registrySetRead).error = none ∧
    (evaluate registrySetRead).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] ∧
    (evaluate registrySetRead).state.toOption.map (fun state => state.world.store) = sealed.store
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.registrySetRead_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_RegistrySetRead
