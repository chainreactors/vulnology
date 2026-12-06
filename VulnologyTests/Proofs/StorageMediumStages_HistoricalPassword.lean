import Vulnology.CWE.StorageMediumStages.HistoricalPassword

namespace VulnologyTests.Proofs.StorageMediumStages_HistoricalPassword

theorem storage_medium_runtime_password_history_keeps_original_setting_after_real_update : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate historicalPassword).error = none ∧
    (evaluate historicalPassword).state.toOption.map (fun state => state.checks.map
      fun checked => (checked.storage.resource.version,checked.storage.carrier.information)) = some [(0,7),(1,8)]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.historicalPassword_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_HistoricalPassword
