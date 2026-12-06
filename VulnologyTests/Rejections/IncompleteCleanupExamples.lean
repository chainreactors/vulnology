import VulnologyTests.Assert
import VulnologyExamples.IncompleteCleanupExamples

namespace VulnologyTests.Rejections.IncompleteCleanupExamples

-- incomplete-cleanup-completed-as-defect
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in IncompleteCleanup safeLiteral pointer 12
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in completed_actual_cleanup_excludes_literal_defect

-- incomplete-cleanup-unused-as-defect
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in IncompleteCleanup unusedLiteral pointer 6
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in allocation_without_actual_use_is_not_459

-- incomplete-cleanup-permanent-as-supporting
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in IncompleteCleanup permanentLiteral pointer 8
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in ordinary_permanent_resource_is_outside_literal_supporting_role

-- incomplete-cleanup-no-stage-as-multistep
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in IncompleteMultistepCleanup noRoutineNote 8
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in no_executed_cleanup_stage_does_not_establish_the_relationship_refinement

-- incomplete-cleanup-same-value-overwrite-as-residue
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in IncompleteMultistepCleanup zeroSafeNote 12
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in overwriting_the_same_numeric_word_removes_original_information

-- incomplete-cleanup-unread-sensitive-cell-as-safe
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in ¬ IncompleteMultistepCleanup unreadSensitiveCellNote 10
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in using_one_public_field_still_requires_removing_other_sensitive_resource_data.1

-- incomplete-cleanup-unknown-body-as-known
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in (observeLiteral (workflow ⟨none⟩) 2 []).1.toOption.isSome = true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-unknown-process-as-known
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in (observeMultistep (workflow omittedErase missingProcess) 2 []).1.toOption.isSome = true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-unknown-sensitivity-as-known
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in (observeMultistep (workflow omittedErase missingSensitivity) 2 []).1.toOption.isSome = true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-partial-overwrite-as-completed
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in (TypedResourceProtocol.lookupAddress (workflow oversizedAfterPrefix).result.state.resource.heap.resources 0).map (fun resource => (resource.words,resource.live)) = some ([0,0],false)
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-first-error-as-success
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in (workflow reversed).result.state.failure = none
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-repair-revokes-historical-defect
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in ¬ IncompleteCleanup reusedHistoricalLiteral pointer 10
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in address_reuse_uses_newest_backing_without_changing_historical_fact.2

-- incomplete-cleanup-changed-host-revokes-original-obligation
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in ¬ IncompleteCleanup originalDeclarationLiteral pointer 10
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in later_host_metadata_does_not_reinterpret_original_obligation

-- incomplete-cleanup-same-value-bytes-as-erasure
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in zeroOmittedLiteral.completedAsRequired pointer 10 = some true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-use-as-cleanup-boundary
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in (observeLiteral (workflow safeCode environment [.acquire 1 11 0 2 [7,8],.use 1 0]) 1 []).1.toOption.isSome = true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-retry-completion-as-defect
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in IncompleteCleanup retryCompletedLiteral pointer 17
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in completed_cleanup_excludes_459 (by rfl : retryCompletedLiteral.completedAsRequired pointer 17 = some true)

-- incomplete-cleanup-cross-pointer-erasure-as-completion
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in isolatedLiteral.completedAsRequired pointer 23 = some true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

-- incomplete-cleanup-old-same-value-epoch-as-current
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in repeatedUseNote.mustRemove 19 pointer 19 ⟨1,0,0⟩
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in actual_new_use_requires_fresh_cleanup_without_resurrecting_old_same_value_epoch.2.1

-- incomplete-cleanup-old-erasure-as-fresh-use-completion
expect_proof_error
example : (
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in repeatedUseLiteral.completedAsRequired pointer 19 = some true
) :=
open CWE CWE.IncompleteCleanupRuntime CWE.IncompleteCleanupExamples in by rfl

end VulnologyTests.Rejections.IncompleteCleanupExamples
