import Vulnology.CWE.StorageMediumStages.PasswordOnly

namespace VulnologyTests.Proofs.StorageMediumStages_PasswordOnly

theorem storage_medium_runtime_initial_password_storage_needs_no_sensitivity_or_login : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate passwordOnly).error = none ∧
    (evaluate passwordOnly).state.toOption.map (fun state => state.checks.length) = some 1
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.passwordOnly_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_PasswordOnly
