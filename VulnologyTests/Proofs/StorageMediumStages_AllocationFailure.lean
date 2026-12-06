import Vulnology.CWE.StorageMediumStages.AllocationFailure

namespace VulnologyTests.Proofs.StorageMediumStages_AllocationFailure

theorem storage_medium_runtime_failed_initial_allocation_keeps_original_suffix_and_prior_heap : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate allocationFailure).continuation = .allocationStopped 1 [⟨1,.structure 1,1,[701]⟩] [.bindWidget 5 pointer false] ∧
    (evaluate allocationFailure).error = some (.heap .addressInUse) ∧
    (evaluate allocationFailure).state.toOption.map (fun state => state.world.heap.resources.map
      fun resource => (resource.address,resource.words)) = some [(0,[700])] ∧
    (evaluate allocationFailure).state.toOption.map (fun state => state.world.heap.audit.map TypedResourceProtocol.Audit.outcome) =
      some [.originated,.error .addressInUse]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.allocationFailure_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_AllocationFailure
