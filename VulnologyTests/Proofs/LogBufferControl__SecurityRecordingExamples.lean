import Vulnology.CWE.LogBufferControl
import VulnologyExamples.SecurityRecordingExamples

namespace VulnologyTests.Proofs.LogBufferControl__SecurityRecordingExamples

theorem case_779_and_400_twelve_recorded_cells_exceed_both_budgets : (
open CWE CWE.SecurityRecordingExamples CWE.SecurityRecordingRuntime in let state := output noisy
  let h := handlingModel environment state
  LoggingOfExcessiveData h () ∧ ImproperLimitedResourceControl (h.buffer () 0 8 (some (stream state).length))
) :=
open CWE CWE.SecurityRecordingExamples CWE.SecurityRecordingRuntime in by
  have excess := excessive_public_cells_hinder_real_processing.1
  refine ⟨excess, LogHandling.excessiveLog_implies_uncontrolledBuffer excess (by decide) rfl ?_⟩
  intro amount within
  change amount ≤ 8
  simpa using within

theorem case_779_twelve_cells_overload_processing_within_reserved_log_storage : (
open CWE CWE.SecurityRecordingExamples CWE.SecurityRecordingRuntime in let state := output noisy
  let h := handlingModel environment state
  LoggingOfExcessiveData h () ∧ ¬ ImproperLimitedResourceControl (h.buffer () 0 16 (some (stream state).length))
) :=
open CWE CWE.SecurityRecordingExamples CWE.SecurityRecordingRuntime in by
  refine ⟨excessive_public_cells_hinder_real_processing.1, LogHandling.boundedLogBuffer_excludes_resourceFailure ?_⟩
  intro cells charged
  have exactSize : 12 = cells := Option.some.inj charged
  exact exactSize ▸ (by decide : 12 ≤ 16)

theorem case_779_no_final_buffer_observation : (
open CWE CWE.SecurityRecordingExamples CWE.SecurityRecordingRuntime in let state := output noisy
  let h := handlingModel environment state
  LoggingOfExcessiveData h () ∧ ¬ ImproperLimitedResourceControl (h.buffer () 0 8 none)
) :=
open CWE CWE.SecurityRecordingExamples CWE.SecurityRecordingRuntime in by
  refine ⟨excessive_public_cells_hinder_real_processing.1, LogHandling.boundedLogBuffer_excludes_resourceFailure ?_⟩
  intro cells impossible
  cases impossible

end VulnologyTests.Proofs.LogBufferControl__SecurityRecordingExamples
