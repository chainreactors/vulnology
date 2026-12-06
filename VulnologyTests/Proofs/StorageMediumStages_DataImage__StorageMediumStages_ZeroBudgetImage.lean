import Vulnology.CWE.StorageMediumStages.DataImage
import Vulnology.CWE.StorageMediumStages.ZeroBudgetImage

namespace VulnologyTests.Proofs.StorageMediumStages_DataImage__StorageMediumStages_ZeroBudgetImage

theorem storage_medium_runtime_data_body_and_budget_failure_are_explicit : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate dataImage).error = some (.file .notExecutable) ∧
    (evaluate zeroBudgetImage).error = some (.file .executionBudget)
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.dataImage_evaluate, StorageMediumStages.zeroBudgetImage_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_DataImage__StorageMediumStages_ZeroBudgetImage
