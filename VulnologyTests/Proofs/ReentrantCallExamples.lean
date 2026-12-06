import VulnologyExamples.ReentrantCallExamples

namespace VulnologyTests.Proofs.ReentrantCallExamples

theorem reentrant_call_guarded_excludes_both : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ∀ initial : Machine, ¬ ConcurrentNonReentrantCall (concurrent guarded) initial ∧
    ¬ UnintendedNestedNonReentrantInvocation (nested guarded) initial
) :=
by intro initial; exact CWE.ReentrantCallExamples.guarded_excludes_both initial

theorem reentrant_call_belief_is_independent : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ¬ UnintendedNestedNonReentrantInvocation (nested {unchecked with believesReentrant := false}) start
) :=
by exact CWE.ReentrantCallExamples.belief_is_independent

theorem reentrant_call_preservation_contract_is_independent : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ¬ UnintendedNestedNonReentrantInvocation (nested {unchecked with assumesUnchanged := false}) start
) :=
by exact CWE.ReentrantCallExamples.preservation_contract_is_independent

theorem reentrant_call_concurrent_same_function_needs_no_damage : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ConcurrentNonReentrantCall (concurrent unchecked) start
) :=
by exact CWE.ReentrantCallExamples.concurrent_same_function_needs_no_damage

theorem reentrant_call_same_context_nested_opportunity : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ConcurrentNonReentrantCall (concurrent recursive) start
) :=
by exact CWE.ReentrantCallExamples.same_context_nested_opportunity

theorem reentrant_call_different_function_influences_sensitive_state : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ConcurrentNonReentrantCall (concurrent unchecked) start
) :=
by exact CWE.ReentrantCallExamples.different_function_influences_sensitive_state

theorem reentrant_call_different_method_entry_effect_is_nested : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in UnintendedNestedNonReentrantInvocation (nested unchecked) start
) :=
by exact CWE.ReentrantCallExamples.different_method_entry_effect_is_nested

theorem reentrant_call_deep_actual_call_path : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in UnintendedNestedNonReentrantInvocation (nested deep) start
) :=
by exact CWE.ReentrantCallExamples.deep_actual_call_path

theorem reentrant_call_same_function_nested_effect : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in UnintendedNestedNonReentrantInvocation (nested recursive) start
) :=
by exact CWE.ReentrantCallExamples.same_function_nested_effect

theorem reentrant_call_restoration_does_not_erase_prior_violation : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in UnintendedNestedNonReentrantInvocation (nested restoring) start
) :=
by exact CWE.ReentrantCallExamples.restoration_does_not_erase_prior_violation

theorem reentrant_call_opportunity_before_any_cell_change : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in (state unchecked [0,1]).cells = start.cells
) :=
by exact CWE.ReentrantCallExamples.opportunity_before_any_cell_change

theorem reentrant_call_restored_final_cells : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in (state restoring [0,2,2,3,4]).cells = start.cells
) :=
by exact CWE.ReentrantCallExamples.restored_final_cells

theorem reentrant_call_own_write_is_not_competition : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ordinaryWrite unchecked (state unchecked [0,2,2,3,4,4,3]) (.tick (some 2))
      (state unchecked [0,2,2,3,4,4,3,2]) original .primary ∧
    ¬ (concurrent unchecked).competing (state unchecked [0,2,2,3,4,4,3]) original original
) :=
by exact CWE.ReentrantCallExamples.own_write_is_not_competition

theorem reentrant_call_same_function_disjoint_state : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let independent := initial .secondary priorTrace
    let before := execute unchecked (ticks [0]) independent
    let after := execute unchecked (ticks [0,1]) independent
    invokes unchecked before (.tick (some 1)) after ⟨1,none,1,.driver,.secondary,0⟩
      ⟨3,some 1,1,.sensitive,.secondary,1⟩ .sensitive .secondary ∧
    ¬ (concurrent unchecked).competing before original ⟨1,none,1,.driver,.secondary,0⟩
) :=
by exact CWE.ReentrantCallExamples.same_function_disjoint_state

theorem reentrant_call_reentrant_local_body_is_real : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in nonReentrant .localCode = false ∧
    (state localProgram [0,2,2,3,4]).cells = start.cells ∧
    (lookup (state localProgram [0,2,2,3,4]) 4).map Activation.localValue = some 1
) :=
by exact CWE.ReentrantCallExamples.reentrant_local_body_is_real

theorem reentrant_call_serial_return_is_not_active_overlap : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ¬ active (state serialProgram [0,2,2,3,2,2,0]) original ∧
    invokes serialProgram (state serialProgram [0,2,2,3,2,2,0]) (.tick (some 1))
      (state serialProgram [0,2,2,3,2,2,0,1]) ⟨1,none,1,.driver,.primary,0⟩
      ⟨4,some 1,1,.sensitive,.primary,1⟩ .sensitive .primary
) :=
by exact CWE.ReentrantCallExamples.serial_return_is_not_active_overlap

theorem reentrant_call_unrelated_root_write_has_no_nested_ancestry : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let result := state unchecked [0,2,2,1,4,4,5]
    result.cells.primary = 7 ∧
    ¬ within result entry ⟨6,some 5,1,.replacement,.primary,3⟩
) :=
by exact CWE.ReentrantCallExamples.unrelated_root_write_has_no_nested_ancestry

theorem reentrant_call_archived_returned_frame_is_not_active : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in known (state serialProgram [0,2,2,3]) entry ∧
    ¬ active (state serialProgram [0,2,2,3]) entry
) :=
by exact CWE.ReentrantCallExamples.archived_returned_frame_is_not_active

theorem reentrant_call_guarded_allows_real_success : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let program := {localProgram with guarded := true}
    let result := perform program (ticks [0,2,2,3,4,4,3,2,2,0]) start
    result.error = none ∧ result.remaining = [] ∧ result.state.cells.primary = 1 ∧
    (lookup result.state 4).map Activation.localValue = some 1
) :=
by exact CWE.ReentrantCallExamples.guarded_allows_real_success

theorem reentrant_call_guarded_rejection_retains_shared_snapshot : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let before := {start with cells := ⟨5,0⟩}
    let events := ticks [0,2,2,3,4]
    let consumed := execute guarded (ticks [0,2,2]) before
    perform guarded events before =
      ⟨record consumed consumed (.tick (some 3)) (.error .protectedState),some .protectedState,[.tick (some 4)]⟩ ∧
    (perform guarded events before).state.scratch.primary = 5
) :=
by exact CWE.ReentrantCallExamples.guarded_rejection_retains_shared_snapshot

theorem reentrant_call_unknown_frame_is_explicit : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in perform unchecked [.tick none,.tick (some 0)] start =
      ⟨record start start (.tick none) (.error .unknownFrame),some .unknownFrame,[.tick (some 0)]⟩
) :=
by exact CWE.ReentrantCallExamples.unknown_frame_is_explicit

theorem reentrant_call_missing_frame_is_explicit : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in perform unchecked [.tick (some 99),.tick (some 0)] start =
      ⟨record start start (.tick (some 99)) (.error .unknownFrame),some .unknownFrame,[.tick (some 0)]⟩
) :=
by exact CWE.ReentrantCallExamples.missing_frame_is_explicit

theorem reentrant_call_wrong_frame_preserves_prefix : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let consumed := state unchecked [0]
    perform unchecked (ticks [0,0,1]) start =
      ⟨record consumed consumed (.tick (some 0)) (.error .wrongFrame),some .wrongFrame,[.tick (some 1)]⟩
) :=
by exact CWE.ReentrantCallExamples.wrong_frame_preserves_prefix

theorem reentrant_call_unknown_function_does_not_execute_reference : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let program := {unchecked with route := .unknownFunction}
    let consumed := state program [0,2,2]
    perform program (ticks [0,2,2,3,1]) start =
      ⟨record consumed consumed (.tick (some 3)) (.error .unknownFunction),some .unknownFunction,[.tick (some 1)]⟩
) :=
by exact CWE.ReentrantCallExamples.unknown_function_does_not_execute_reference

theorem reentrant_call_unknown_resource_does_not_execute_reference : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let program := {unchecked with route := .unknownResource}
    let consumed := state program [0,2,2]
    perform program (ticks [0,2,2,3,1]) start =
      ⟨record consumed consumed (.tick (some 3)) (.error .unknownResource),some .unknownResource,[.tick (some 1)]⟩
) :=
by exact CWE.ReentrantCallExamples.unknown_resource_does_not_execute_reference

theorem reentrant_call_late_error_retains_actual_write_and_history : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let consumed := state unchecked [0,2,2,3]
    let result := perform unchecked (ticks [0,2,2,3] ++ [.unsupported 91,.tick (some 1)]) start
    result = ⟨record consumed consumed (.unsupported 91) (.error .unsupportedPrimitive),
      some .unsupportedPrimitive,[.tick (some 1)]⟩ ∧ result.state.cells.primary = 7
) :=
by exact CWE.ReentrantCallExamples.late_error_retains_actual_write_and_history

theorem reentrant_call_inactive_frame_is_explicit : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let consumed := state serialProgram [0,2,2,3,2,2,0]
    perform serialProgram (ticks [0,2,2,3,2,2,0,0,1]) start =
      ⟨record consumed consumed (.tick (some 0)) (.error .inactiveFrame),some .inactiveFrame,[.tick (some 1)]⟩
) :=
by exact CWE.ReentrantCallExamples.inactive_frame_is_explicit

theorem reentrant_call_duplicate_frame_is_rejected : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let before := {start with nextId := 0}
    perform unchecked (ticks [0,1]) before =
      ⟨record before before (.tick (some 0)) (.error .duplicateFrame),some .duplicateFrame,[.tick (some 1)]⟩
) :=
by exact CWE.ReentrantCallExamples.duplicate_frame_is_rejected

theorem reentrant_call_invalid_pc_is_explicit : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in let before := modify start 0 fun frame => {frame with pc := 99}
    perform unchecked (ticks [0,1]) before =
      ⟨record before before (.tick (some 0)) (.error .pastEnd),some .pastEnd,[.tick (some 1)]⟩
) :=
by exact CWE.ReentrantCallExamples.invalid_pc_is_explicit

theorem reentrant_call_existing_first_error_and_suffix_are_exact : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ∀ events : List Event, let before := {start with failure := some .unknownResource}
    perform unchecked events before = ⟨before,some .unknownResource,events⟩
) :=
by intro events; exact CWE.ReentrantCallExamples.existing_first_error_and_suffix_are_exact events

end VulnologyTests.Proofs.ReentrantCallExamples
