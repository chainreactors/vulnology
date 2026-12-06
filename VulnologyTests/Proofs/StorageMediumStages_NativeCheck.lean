import Vulnology.CWE.StorageMediumStages.NativeCheck

namespace VulnologyTests.Proofs.StorageMediumStages_NativeCheck

theorem storage_medium_runtime_no_native_acl_and_external_denial_are_independent : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate nativeCheck).error = none ∧
    (evaluate nativeCheck).state.toOption.map (fun state => state.checks.map Checked.focus) = some [.nativeACL,.access]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.nativeCheck_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_NativeCheck
