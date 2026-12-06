import Vulnology.CWE.CleanupRelease
import VulnologyExamples.IncompleteCleanupExamples

namespace VulnologyTests.Proofs.CleanupRelease__IncompleteCleanupExamples

theorem case_459_and_404_used_lifetime_still_awaits_required_release : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in
  IncompleteCleanup releaseOmittedLiteral pointer 10 ∧
    ImproperResourceRelease (releaseContract (workflow omittedRelease)) pointer 10
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by
  let run := workflow omittedRelease
  let endRecord := run.result.state.boundaries[0]?.get (by rfl)
  refine ⟨partial_erasure_and_omitted_release_are_distinct_literal_defects.2,
    ⟨endRecord, rfl, rfl⟩, ⟨endRecord, ⟨rfl, rfl⟩, Or.inr rfl⟩, ?_⟩
  rintro ⟨tick, _, receipt, _⟩
  change run.result.state.trace[tick]? = some (.completed pointer .release) at receipt
  have observed := List.mem_map_of_mem (f := redact) (List.mem_of_getElem? receipt)
  exact (by decide : SummaryEvent.completed .release ∉ run.result.state.trace.map redact) observed

theorem case_459_erasure_omitted_after_correct_lifetime_release : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in
  IncompleteCleanup omittedLiteral pointer 10 ∧
    ¬ ImproperResourceRelease (releaseContract (workflow omittedErase)) pointer 10
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by
  let run := workflow omittedErase
  let origin := run.result.state.births[0]?.get (by rfl)
  refine ⟨actual_use_and_host_end_with_omitted_erasure_is_459, fun bad => ?_⟩
  exact bad.2.2 ⟨7, Or.inl (by decide : 7 < 10), rfl, origin, by decide, rfl, rfl⟩

end VulnologyTests.Proofs.CleanupRelease__IncompleteCleanupExamples
