import VulnologyExamples.ResourcePhaseExamples

namespace VulnologyTests.Proofs.ResourcePhaseExamples

theorem resource_phase_configure : (
open CWE CWE.ResourcePhaseExamples in OperationInWrongPhase (service 7 (some .configure)) 7 .serving
) :=
CWE.ResourcePhaseExamples.configure_while_serving

theorem resource_phase_read : (
open CWE CWE.ResourcePhaseExamples in ¬ OperationInWrongPhase (service 7 (some .read)) 7 .serving
) :=
CWE.ResourcePhaseExamples.read_while_serving

theorem resource_phase_no_operation : (
open CWE CWE.ResourcePhaseExamples in ∀ t, ¬ OperationInWrongPhase (service 7 none) 7 t
) :=
CWE.ResourcePhaseExamples.no_operation

theorem resource_phase_other_generation : (
open CWE CWE.ResourcePhaseExamples in ∀ t, ¬ OperationInWrongPhase (service 8 (some .configure)) 7 t
) :=
CWE.ResourcePhaseExamples.different_generation

theorem resource_phase_reachable : (
open CWE CWE.ResourcePhaseExamples in ImproperResourceControl ((service 7 (some .configure)).protocol publish) .building
) :=
CWE.ResourcePhaseExamples.configure_after_publication

theorem resource_phase_release_owner : (
open CWE CWE.ResourcePhaseExamples in PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 7 1 .product) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.release_while_needed .product

theorem resource_phase_release_reader : (
open CWE CWE.ResourcePhaseExamples in PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 7 1 .reader) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.release_while_needed .reader

theorem resource_phase_failed_close : (
open CWE CWE.ResourcePhaseExamples in ∀ owner, ¬ PrematureResourceRelease (ResourceExamples.history (closeLog false)) (outstanding 7 1 owner) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.failed_close

theorem resource_phase_other_lease : (
open CWE CWE.ResourcePhaseExamples in ∀ owner, ¬ PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 8 1 owner) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.other_generation_intent

theorem resource_phase_ended_intent : (
open CWE CWE.ResourcePhaseExamples in ∀ owner, ¬ PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 7 0 owner) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.ended_intent

theorem resource_phase_no_later_use : (
open CWE CWE.ResourcePhaseExamples in PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 7 1 .reader) 7 ⟨1, by decide⟩ ∧ ¬ ∃ t, OperationAfterRelease (ResourceExamples.history (closeLog true)) 7 t
) :=
CWE.ResourcePhaseExamples.premature_close_without_later_operation

theorem resource_phase_revoked_use : (
open CWE CWE.ResourcePhaseExamples in OperationInWrongPhase (ResourceExamples.history ResourceExamples.revoked).operationPhase 0 ⟨2, by decide⟩ ∧ ¬ PrematureResourceRelease (ResourceExamples.history ResourceExamples.revoked) (outstanding 0 2 .reader) 0 ⟨2, by decide⟩
) :=
CWE.ResourcePhaseExamples.stale_operation_without_premature_close

end VulnologyTests.Proofs.ResourcePhaseExamples
