import Vulnology.CWE.StorageMediumStages.WidgetUse

namespace VulnologyTests.Proofs.StorageMediumStages_WidgetUse

theorem storage_medium_runtime_masked_widget_renders_from_actual_unchanged_buffer : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate widgetUse).error = none ∧
    (evaluate widgetUse).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[700]] ∧
    (evaluate widgetUse).state.toOption.map (fun state => state.rendered.map Rendered.words) = some [[0]] ∧
    (evaluate widgetUse).state.toOption.map (fun state => state.world.heap.resources.map
      TypedResourceProtocol.Resource.words) = some [[700]]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.widgetUse_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_WidgetUse
