import Vulnology.CWE.StorageMediumStages.WidgetChecks

namespace VulnologyTests.Proofs.StorageMediumStages_WidgetChecks

theorem storage_medium_runtime_actual_widget_binding_has_overlapping_gui_and_memory_roles : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in (evaluate widgetChecks).error = none ∧
    (evaluate widgetChecks).state.toOption.map (fun state => state.checks.map Checked.focus) = some [.gui,.memory]
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumRuntimeExamples in by
  simp only [StorageMediumStages.widgetChecks_evaluate]
  exact ⟨rfl,rfl⟩

end VulnologyTests.Proofs.StorageMediumStages_WidgetChecks
