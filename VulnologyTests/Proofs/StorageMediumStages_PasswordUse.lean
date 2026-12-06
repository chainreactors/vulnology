import Vulnology.CWE.StorageMediumStages.PasswordUse

namespace VulnologyTests.Proofs.StorageMediumStages_PasswordUse

theorem storage_medium_runtime_actual_password_compare_and_update_read_and_write_same_file : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate passwordUse).error = none ∧
    (evaluate passwordUse).state.toOption.map (fun state => state.comparisons.map Comparison.matched) = some [true] ∧
    (evaluate passwordUse).state.toOption.map (fun state => state.world.passwords.map
      fun passwords => passwords.map Password.current) = some (some [8])
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.passwordUse_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_PasswordUse
