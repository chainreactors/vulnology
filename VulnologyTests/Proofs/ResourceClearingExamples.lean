import VulnologyExamples.ResourceClearingExamples

namespace VulnologyTests.Proofs.ResourceClearingExamples

theorem resource_clearing_manual_no_226 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ occurrence, ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel secure referencePolicy moveCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in manual_copy_clear_release_excludes_226

theorem resource_clearing_manual_no_244 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ occurrence, ¬ SensitiveHeapBufferReallocation (reallocationModel secure referencePolicy moveCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in manual_move_is_not_realloc_244

theorem resource_clearing_in_place_no_226 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ occurrence, ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel inPlace referencePolicy inPlaceCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in reserved_in_place_is_not_reuse_226

theorem resource_clearing_failed_realloc_no_226 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ occurrence, ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel moving referencePolicy failedCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in failed_allocator_is_not_a_release_226

theorem resource_clearing_partial_can_be_complete_for_secrets : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ occurrence, ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel twoCellProgram referencePolicy moveCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in partial_clear_can_remove_every_sensitive_value

theorem resource_clearing_supported_sizes_available : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ size, size ∈ [1,2,3,4] → let actual := execution secure referencePolicy [.acquire 1 (some 1) 0 size (List.replicate size 7),.resize 1 10 4]; actual.error = none ∧ wordsAt actual.state 0 = some (List.replicate size 0) ∧ wordsAt actual.state 10 = some (List.replicate size 7 ++ List.replicate (4-size) 0)
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in every_supported_size_really_moves

theorem resource_clearing_clear_all_cells : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ (words : List Int), MemoryClearing.clearPrefix 0 words.length words = List.replicate words.length 0
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in clear_full_writes_every_cell

theorem resource_clearing_all_error_history : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ program policy state command, (dispatch program policy state command).1.errors = state.errors ++ (dispatch program policy state command).2.toList
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in every_error_is_appended

theorem resource_clearing_real_first_error_runs : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ program policy commands state, state.errors = [] → ∃ events, TransitionSystem.Runs (Step program policy) state events (drive program policy state commands).1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in drive_has_real_first_failure_run

theorem resource_clearing_no_action_after_error : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ program policy state command after, state.errors ≠ [] → ¬ Step program policy state command after
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in no_action_after_first_error

theorem resource_clearing_full_history : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∀ operation request history, execute operation request history = (operation request,history ++ [⟨request.occurrence,operation request⟩])
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in complete_history

theorem resource_clearing_actual_moving_realloc_244 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveHeapBufferReallocation (reallocationModel moving referencePolicy moveCommands) 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in actual_moving_realloc_244

theorem resource_clearing_actual_moving_release_226_without_read : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel moving referencePolicy moveCommands) 3 ∧
    readValues (execution moving referencePolicy moveCommands).state = []
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in actual_moving_release_226_without_read

theorem resource_clearing_partial_clearing_leaves_actual_sensitive_tail : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel firstCellProgram referencePolicy moveCommands) 3 ∧
    wordsAt (execution firstCellProgram referencePolicy moveCommands).state 0 = some [0,8,9]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in partial_clearing_leaves_actual_sensitive_tail

theorem resource_clearing_real_copy_preserves_legitimate_data : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution secure referencePolicy readCommands; actual.error = none ∧ readValues actual.state = [7,8,9] ∧
    wordsAt actual.state 0 = some [0,0,0] ∧ wordsAt actual.state 10 = some [7,8,9,0] ∧
    actual.state.heap.nextLifetime = 3 ∧ actual.state.heap.audit.length = 6
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in real_copy_preserves_legitimate_data

theorem resource_clearing_clear_before_copy_is_a_false_repair : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution {secure with resize := .clearThenCopy} referencePolicy readCommands; actual.error = none ∧ readValues actual.state = [0,0,0] ∧
    wordsAt actual.state 10 = some [0,0,0,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in clear_before_copy_is_a_false_repair

theorem resource_clearing_actual_short_write_reuse_exposes_tail : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution secure referencePolicy reuseCommands; actual.error = none ∧ wordsAt actual.state 0 = some [9,8,9] ∧ readValues actual.state = [8] ∧
    actual.state.heap.nextLifetime = 3 ∧ actual.state.heap.resources.length = 2
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in actual_short_write_reuse_exposes_tail

theorem resource_clearing_short_reuse_has_actual_226 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel secure referencePolicy reuseCommands) 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in short_reuse_has_actual_226

theorem resource_clearing_alias_clearing_changes_real_same_lifetime : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution secure referencePolicy [secret,.alias 1 2,.clear 1,.read 2 0]; actual.error = none ∧ readValues actual.state = [0] ∧ wordsAt actual.state 0 = some [0,0,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in alias_clearing_changes_real_same_lifetime

theorem resource_clearing_pointer_clearing_does_not_clear_storage : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution {secure with clear := .pointerOnly} referencePolicy [secret,.alias 1 2,.clear 1,.read 2 0,.release 2]; actual.error = none ∧ readValues actual.state = [7] ∧ wordsAt actual.state 0 = some [7,8,9]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in pointer_clearing_does_not_clear_storage

theorem resource_clearing_late_new_block_clear_cannot_clear_old_block : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution moving referencePolicy (moveCommands ++ [.clear 1]); actual.error = none ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [0,0,0,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in late_new_block_clear_cannot_clear_old_block

theorem resource_clearing_actual_in_place_realloc_244 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveHeapBufferReallocation (reallocationModel inPlace referencePolicy inPlaceCommands) 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in actual_in_place_realloc_244

theorem resource_clearing_same_address_realloc_invalidates_old_alias : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution inPlace referencePolicy [secret,.alias 1 2,.resize 1 0 4,.read 2 0]; actual.error = some (.heap .staleLifetime) ∧ actual.state.heap.nextLifetime = 3 ∧
    wordsAt actual.state 0 = some [7,8,9,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in same_address_realloc_invalidates_old_alias

theorem resource_clearing_actual_failed_allocator_still_called_realloc_244 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveHeapBufferReallocation (reallocationModel moving referencePolicy failedCommands) 2
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in actual_failed_allocator_still_called_realloc_244

theorem resource_clearing_failed_allocator_retains_heap_error_and_stops : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution moving referencePolicy failedCommands; actual.error = some (.heap .addressInUse) ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    actual.state.heap.resources.length = 2 ∧ actual.state.heap.audit.length = 3 ∧
    actual.state.errors = [.heap .addressInUse]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in failed_allocator_retains_heap_error_and_stops

theorem resource_clearing_unknown_clear_retains_allocated_copy : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution {secure with clear := .unknown} referencePolicy moveCommands; actual.error = some .unknownClearBehavior ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [7,8,9,0] ∧ actual.state.heap.resources.length = 2 ∧
    actual.state.errors = [.unknownClearBehavior] ∧ (boundaries actual.state).length = 0
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in unknown_clear_retains_allocated_copy

theorem resource_clearing_unknown_policy_and_identity_are_retained : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in (evaluate moving ⟨921,none,some moveCommands⟩).error = some .unknownPolicy ∧
    (execution moving {referencePolicy with pool := none} moveCommands).error = some .unknownPool ∧
    (calls (execution moving {referencePolicy with pool := none} moveCommands).state).length = 0 ∧
    (execution moving referencePolicy [.acquire 1 none 0 3 [7,8,9]]).error = some .unknownActor
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in unknown_policy_and_identity_are_retained

theorem resource_clearing_unknown_or_ambiguous_sensitivity_is_not_public : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in (execution moving {referencePolicy with sensitivity := none} moveCommands).error = some .unknownSensitivity ∧
    (execution moving {referencePolicy with sensitivity := some [(7,true),(7,true)]} moveCommands).error =
      some .ambiguousSensitivity ∧
    (calls (execution moving {referencePolicy with sensitivity := none} moveCommands).state).length = 0
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in unknown_or_ambiguous_sensitivity_is_not_public

theorem resource_clearing_unknown_release_approval_is_not_denial : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let policy := { referencePolicy with
      authorization := some (([0,7,8,9] : List Int).map fun word => ((1,word),true)) }
    (execution moving policy moveCommands).error = some .unknownAuthorization ∧
    (calls (execution moving policy moveCommands).state).length = 0 ∧
    wordsAt (execution moving policy moveCommands).state 0 = some [7,8,9]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in unknown_release_approval_is_not_denial

theorem resource_clearing_critical_transition_226_without_release : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse criticalModel ()
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in critical_transition_226_without_release

theorem resource_clearing_actual_moving_alignment_implies_226 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ∃ occurrence, SensitiveInformationNotClearedBeforeReuse
      (clearingModel moving referencePolicy moveCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in actual_moving_alignment_implies_226

theorem resource_clearing_ordinary_free_is_226_but_not_244 : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel secure referencePolicy freeCommands) 1 ∧
    ∀ occurrence, ¬ SensitiveHeapBufferReallocation (reallocationModel secure referencePolicy freeCommands) occurrence
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in ordinary_free_is_226_but_not_244

theorem resource_clearing_clearing_a_released_alias_is_a_real_error : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution moving referencePolicy [secret,.alias 1 2,.resize 1 10 4,.clear 2]; actual.error = some (.heap .released) ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [7,8,9,0] ∧ actual.state.errors = [.heap .released]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in clearing_a_released_alias_is_a_real_error

theorem resource_clearing_elided_clear_is_not_an_actual_overwrite : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution {secure with clear := .elided} referencePolicy moveCommands; actual.error = none ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    wordsAt actual.state 10 = some [7,8,9,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in elided_clear_is_not_an_actual_overwrite

theorem resource_clearing_oversized_clear_is_not_silently_clamped : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in let actual := execution {secure with clear := .firstCells 4} referencePolicy [secret,.clear 1]; actual.error = some .oversizedClear ∧ wordsAt actual.state 0 = some [7,8,9] ∧
    actual.state.errors = [.oversizedClear]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in oversized_clear_is_not_silently_clamped

end VulnologyTests.Proofs.ResourceClearingExamples
