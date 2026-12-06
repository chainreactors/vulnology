import Vulnology.CWE.StorageMediumStages.RegistryUse

namespace VulnologyTests.Proofs.StorageMediumStages_RegistryUse

theorem storage_medium_runtime_registry_facade_really_removes_same_checked_node : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate registryUse).error = some (.file .unknownPath) ∧
    (evaluate registryUse).state.toOption.map (fun state => state.world.store) = some [⟨0,none,0,.directory⟩] ∧
    (evaluate registryUse).state.toOption.map (fun state => state.checks.map Checked.focus) = some [.registry]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.registryUse_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_RegistryUse
