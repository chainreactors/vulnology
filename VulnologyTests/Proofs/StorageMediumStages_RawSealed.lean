import Vulnology.CWE.StorageMediumStages.RawSealed

namespace VulnologyTests.Proofs.StorageMediumStages_RawSealed

theorem storage_medium_runtime_raw_read_yields_stored_handle_and_recovery_error_retains_it : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate rawSealed).error = some .unknownKeys ∧
    (evaluate rawSealed).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] ∧
    (evaluate rawSealed).state.toOption.map (fun state => state.recoveries.length) = some 0 ∧
    (evaluate rawSealed).state.toOption.map (fun state => state.trace) =
      some [.started .initialStorage,.initialStorage,.completed .initialStorage,
        .started (.command 0),.read,.completed (.command 0),
        .started (.command 1),.failed .unknownKeys]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.rawSealed_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_RawSealed
