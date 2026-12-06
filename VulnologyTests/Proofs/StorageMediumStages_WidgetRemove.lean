import Vulnology.CWE.StorageMediumStages.WidgetRemove

namespace VulnologyTests.Proofs.StorageMediumStages_WidgetRemove

theorem storage_medium_runtime_removing_widget_releases_lifetime_but_does_not_claim_physical_zeroization : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate widgetRemove).error = some .unknownWidget ∧
    (evaluate widgetRemove).state.toOption.map (fun state => state.world.heap.resources.map
      fun resource => (resource.live,resource.words)) = some [(false,[700])] ∧
    (evaluate widgetRemove).state.toOption.map (fun state => state.checks.length) = some 1
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.widgetRemove_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_WidgetRemove
