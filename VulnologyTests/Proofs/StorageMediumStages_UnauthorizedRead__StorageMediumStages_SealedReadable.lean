import Vulnology.CWE.StorageMediumStages.UnauthorizedRead
import Vulnology.CWE.StorageMediumStages.SealedReadable

namespace VulnologyTests.Proofs.StorageMediumStages_UnauthorizedRead__StorageMediumStages_SealedReadable

theorem storage_medium_runtime_actual_cleartext_read_recovers_information_and_sealed_read_does_not : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate unauthorizedRead).error = none ∧
    (evaluate unauthorizedRead).state.toOption.map (fun state => state.recoveries.map Recovery.values) = some [[7]] ∧
    (evaluate sealedReadable).error = none ∧
    (evaluate sealedReadable).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] ∧
    (evaluate sealedReadable).state.toOption.map (fun state => state.recoveries.map Recovery.values) = some [[]]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.unauthorizedRead_evaluate,StorageMediumStages.sealedReadable_evaluate]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_UnauthorizedRead__StorageMediumStages_SealedReadable
