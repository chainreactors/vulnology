import Vulnology.CWE.StorageMediumStages.UnknownSensitivity

namespace VulnologyTests.Proofs.StorageMediumStages_UnknownSensitivity

theorem storage_medium_runtime_missing_sensitivity_does_not_rollback_prior_storage_or_run_suffix : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate unknownSensitivity).error = some .unknownSensitivity ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.world.version) = some 1 ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.world.store) = sealed.store ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.trace) =
      some [.started .initialStorage,.initialStorage,.completed .initialStorage,
        .started (.command 0),.stored,.completed (.command 0),
        .started (.command 1),.failed .unknownSensitivity]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.unknownSensitivity_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem storage_medium_runtime_failed_command_has_exact_original_frame_and_unexecuted_suffix : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate unknownSensitivity).continuation = .commandStopped 1 [.remove (.file [10])] ∧
    (evaluate unknownSensitivity).input = unknownSensitivity ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.failureAt) = some (some (.command 1)) ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.frames.map OperationFrame.position) =
      some [.initialStorage,.initialStorage,.command 0,.command 0,.command 1,.command 1]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.unknownSensitivity_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_UnknownSensitivity
