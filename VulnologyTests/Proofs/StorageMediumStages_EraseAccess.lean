import Vulnology.CWE.StorageMediumStages.EraseAccess

namespace VulnologyTests.Proofs.StorageMediumStages_EraseAccess

theorem storage_medium_runtime_sealed_erase_access_check_does_not_require_plaintext_or_keys : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate eraseAccess).error = none ∧
    (evaluate eraseAccess).state.toOption.map (fun state => state.world.store) = sealed.store
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.eraseAccess_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_EraseAccess
