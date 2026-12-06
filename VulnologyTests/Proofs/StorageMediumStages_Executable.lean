import Vulnology.CWE.StorageMediumStages.Executable

namespace VulnologyTests.Proofs.StorageMediumStages_Executable

theorem storage_medium_runtime_executable_is_real_runnable_source_and_is_also_a_file : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate executable).error = none ∧
    (evaluate executable).state.toOption.map (fun state => state.images.map Image.output) = some [[0]] ∧
    (evaluate executable).state.toOption.map (fun state => state.checks.map Checked.focus) =
      some [.executable,.executable,.file,.file]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.executable_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_Executable
