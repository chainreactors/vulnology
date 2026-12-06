import Vulnology.CWE.StorageMediumStages.WidgetRewrite

namespace VulnologyTests.Proofs.StorageMediumStages_WidgetRewrite

theorem storage_medium_runtime_widget_set_really_overwrites_backing_words : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate widgetRewrite).error = none ∧
    (evaluate widgetRewrite).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.widgetRewrite_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_WidgetRewrite
