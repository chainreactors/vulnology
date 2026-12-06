import Vulnology.CWE.StorageMediumStages.UnknownNative

namespace VulnologyTests.Proofs.StorageMediumStages_UnknownNative

theorem storage_medium_runtime_unknown_native_acl_is_error_after_preserving_actual_storage : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate unknownNative).error = some .unknownNativeACL ∧
    (evaluate unknownNative).state.toOption.map (fun state => state.world.store) = sealed.store ∧
    (evaluate unknownNative).state.toOption.map (fun state => state.trace) =
      some [.started .initialStorage,.initialStorage,.completed .initialStorage,
        .started (.command 0),.failed .unknownNativeACL]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.unknownNative_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_UnknownNative
