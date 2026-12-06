import Vulnology.CWE.StorageMediumStages.SealedPasswordCompare

namespace VulnologyTests.Proofs.StorageMediumStages_SealedPasswordCompare

theorem storage_medium_runtime_sealed_password_with_actual_key_is_still_usable : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate sealedPasswordCompare).error = none ∧
    (evaluate sealedPasswordCompare).state.toOption.map
      (fun state => state.comparisons.map Comparison.matched) = some [true] ∧
    (evaluate sealedPasswordCompare).state.toOption.map
      (fun state => state.checks.map Checked.focus) = some [.password]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.sealedPasswordCompare_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_SealedPasswordCompare
