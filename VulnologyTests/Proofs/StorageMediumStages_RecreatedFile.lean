import Vulnology.CWE.StorageMediumStages.RecreatedFile

namespace VulnologyTests.Proofs.StorageMediumStages_RecreatedFile

theorem storage_medium_runtime_recreate_same_node_id_is_a_new_snapshot : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate recreatedFile).error = none ∧
    (evaluate recreatedFile).state.toOption.map (fun state => state.checks.map
      fun checked => (checked.storage.resource.version,checked.storage.carrier)) =
      some [(0,.clear 7),(2,.idealSealed 50 7)] ∧
    (evaluate recreatedFile).state.toOption.map (fun state => state.world.filePaths) = some [(1,[10])] ∧
    (evaluate recreatedFile).state.toOption.map (fun state => state.checks.map
      fun checked => checked.storage.snapshot.store) = some
      [StorageMediumBoundaryExamples.store, sealed.store.get (by rfl)]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.recreatedFile_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_RecreatedFile
