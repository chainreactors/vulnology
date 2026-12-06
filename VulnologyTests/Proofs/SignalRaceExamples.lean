import VulnologyExamples.SignalRaceExamples

namespace VulnologyTests.Proofs.SignalRaceExamples

theorem signal_race_regular_interrupted_observation : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalTimingRace (execution reference) (timing reference) (initial reference)
) :=
by exact CWE.SignalRaceExamples.regular_interrupted_observation

theorem signal_race_temporary_inconsistency_precedes_signal : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in regularBusy.primary = 1 ∧ busy regularBusy .primary = true ∧
    (step reference regularEntered (.run 1)).observations = [⟨1, .primary, 1⟩] ∧
    (step reference regularEntered (.run 1)).failure = some .inconsistentObservation
) :=
by exact CWE.SignalRaceExamples.temporary_inconsistency_precedes_signal

theorem signal_race_handler_interrupted_by_other_handler : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalTimingRace (execution nested) (timing nested) (initial nested)
) :=
by exact CWE.SignalRaceExamples.handler_interrupted_by_other_handler

theorem signal_race_same_handler_two_signals_reenter : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalTimingRace (execution reentrant) (timing reentrant) (initial reentrant)
) :=
by exact CWE.SignalRaceExamples.same_handler_two_signals_reenter

theorem signal_race_actual_nonlocal_transfer_violates_return : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalReturnRace (execution escaping) (control escaping) (initial escaping)
) :=
by exact CWE.SignalRaceExamples.actual_nonlocal_transfer_violates_return

theorem signal_race_nonlocal_error_retains_actual_destination : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step escaping escapeEntered (.run 1)).escaped = some 7 ∧
    (step escaping escapeEntered (.run 1)).frames = [] ∧
    (step escaping escapeEntered (.run 1)).transfers = [⟨1, .escape 7⟩] ∧
    (step escaping escapeEntered (.run 1)).failure = some .returnContractViolation
) :=
by exact CWE.SignalRaceExamples.nonlocal_error_retains_actual_destination

theorem signal_race_approved_nonlocal_transfer_is_not_return_race : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in ¬ SignalReturnRace (execution permittedEscape) (control permittedEscape) (initial permittedEscape)
) :=
by exact CWE.SignalRaceExamples.approved_nonlocal_transfer_is_not_return_race

theorem signal_race_sequential_single_signal_entry_once : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalCardinalityRace (execution entryOnce) (cardinality entryOnce) e0
) :=
by exact CWE.SignalRaceExamples.sequential_single_signal_entry_once

theorem signal_race_second_entry_needs_no_second_effect : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in e4.failure = some .entryLimitExceeded ∧ entryCount e4 90 .first = 2 ∧
    effectCount e4 90 .first .primary = 1 ∧ e4.frames.head?.map Frame.activation = some 2 ∧
    (perform entryOnce [.deliver 0, .run 1, .run 1, .deliver 0, .run 2] e0).remaining = [.run 2]
) :=
by exact CWE.SignalRaceExamples.second_entry_needs_no_second_effect

theorem signal_race_nested_effect_only_cardinality : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalCardinalityRace (execution effectOnce) (cardinality effectOnce) n0
) :=
by exact CWE.SignalRaceExamples.nested_effect_only_cardinality

theorem signal_race_nested_effect_error_preserves_both_effects : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in effectOnce.firstEntry = .unrestricted ∧ n5.primary = 2 ∧
    effectCount n5 90 .first .primary = 2 ∧ n5.failure = some .effectLimitExceeded
) :=
by exact CWE.SignalRaceExamples.nested_effect_error_preserves_both_effects

theorem signal_race_cardinality_subjects_are_distinct : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (cardinality entryOnce).requiresAtMostOnce .first 90 .handlerEntry ∧
    ¬ (cardinality entryOnce).requiresAtMostOnce .first 90 (.effect .primary) ∧
    ¬ (cardinality effectOnce).requiresAtMostOnce .first 90 .handlerEntry ∧
    (cardinality effectOnce).requiresAtMostOnce .first 90 (.effect .primary)
) :=
by exact CWE.SignalRaceExamples.cardinality_subjects_are_distinct

theorem signal_race_timing_establishes_364 : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerRace (execution reference) (timing reference) (control reference) (cardinality reference) (initial reference)
) :=
by exact CWE.SignalRaceExamples.timing_establishes_364

theorem signal_race_nonlocal_establishes_364 : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerRace (execution escaping) (timing escaping) (control escaping) (cardinality escaping) (initial escaping)
) :=
by exact CWE.SignalRaceExamples.nonlocal_establishes_364

theorem signal_race_sequential_once_establishes_364 : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerRace (execution entryOnce) (timing entryOnce) (control entryOnce) (cardinality entryOnce) e0
) :=
by exact CWE.SignalRaceExamples.sequential_once_establishes_364

theorem signal_race_guard_rejects_before_second_entry : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (perform guardedEntry [.deliver 0, .run 1, .run 1, .deliver 0] (initial guardedEntry)).error = none ∧
    entryCount (execute guardedEntry [.deliver 0, .run 1, .run 1, .deliver 0] (initial guardedEntry)) 90 .first = 1 ∧
    (execute guardedEntry [.deliver 0, .run 1, .run 1, .deliver 0] (initial guardedEntry)).frames.head?.map Frame.activation = some 0
) :=
by exact CWE.SignalRaceExamples.guard_rejects_before_second_entry

theorem signal_race_guard_rejects_before_observation : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in guardedResult.failure = none ∧ guardedResult.observations = [] ∧
    guardedResult.actions = guardedActive.actions ∧
    ¬ (timing guardedObservation).access guardedActive (.run 1) guardedResult .first 1 .primary
) :=
by exact CWE.SignalRaceExamples.guard_rejects_before_observation

theorem signal_race_masking_blocks_delivery_without_entry : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step masked maskedBefore (.deliver 0)).entries = [] ∧
    (step masked maskedBefore (.deliver 0)).failure = none ∧
    (step masked maskedBefore (.deliver 0)).trace = maskedBefore.trace ++ [(2, .deliver 0, .blocked)] ∧
    ¬ (execution masked).delivers maskedBefore (.deliver 0) (step masked maskedBefore (.deliver 0)) .first .first 1 (.frame 0)
) :=
by exact CWE.SignalRaceExamples.masking_blocks_delivery_without_entry

theorem signal_race_atomic_access_is_real_and_permitted : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step atomicCode atomicActive (.run 1)).primary = 2 ∧
    (timing atomicCode).access atomicActive (.run 1) (step atomicCode atomicActive (.run 1)) .first 1 .primary ∧
    (timing atomicCode).permitted atomicActive (.run 1) (.frame 0) .primary .stableResource
) :=
by exact CWE.SignalRaceExamples.atomic_access_is_real_and_permitted

theorem signal_race_unrelated_resource_cannot_borrow_window : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step otherResource otherActive (.run 1)).observations = [⟨1, .secondary, 0⟩] ∧
    (step otherResource otherActive (.run 1)).failure = none ∧
    ¬ (timing otherResource).sensitiveWork otherActive (.frame 0) .secondary .stableResource
) :=
by exact CWE.SignalRaceExamples.unrelated_resource_cannot_borrow_window

theorem signal_race_unrelated_handler_cannot_borrow_action : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in ¬ (timing reference).access regularEntered (.run 1) (step reference regularEntered (.run 1)) .second 1 .primary ∧
    ¬ (execution reference).suspended regularEntered 1 (.frame 99)
) :=
by exact CWE.SignalRaceExamples.unrelated_handler_cannot_borrow_action

theorem signal_race_repeated_idempotent_effect_has_no_once_requirement : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (execute idempotent [.deliver 0, .run 1, .run 1, .deliver 0, .run 2, .run 2] (initial idempotent)).primaryFlag = true ∧
    (execute idempotent [.deliver 0, .run 1, .run 1, .deliver 0, .run 2, .run 2] (initial idempotent)).failure = none ∧
    ¬ SignalCardinalityRace (execution idempotent) (cardinality idempotent) (initial idempotent)
) :=
by exact CWE.SignalRaceExamples.repeated_idempotent_effect_has_no_once_requirement

theorem signal_race_safe_multiple_signal_association : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in MultipleSignalsSameHandler (codeView pureSignals) .first ∧
    ¬ SignalHandlerRace (execution pureSignals) (timing pureSignals) (control pureSignals) (cardinality pureSignals) (initial pureSignals)
) :=
by exact CWE.SignalRaceExamples.safe_multiple_signal_association

theorem signal_race_nonreentrant_static_call_does_not_prove_dynamic_race : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerNonReentrantCall (codeView staticOnly) .first ∧
    ¬ SignalHandlerRace (execution staticOnly) (timing staticOnly) (control staticOnly) (cardinality staticOnly) (initial staticOnly)
) :=
by exact CWE.SignalRaceExamples.nonreentrant_static_call_does_not_prove_dynamic_race

theorem signal_race_async_unsafe_static_code_does_not_prove_dynamic_race : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerAsyncUnsafe (codeView staticInline) .first ∧
    ¬ SignalHandlerRace (execution staticInline) (timing staticInline) (control staticInline) (cardinality staticInline) (initial staticInline)
) :=
by exact CWE.SignalRaceExamples.async_unsafe_static_code_does_not_prove_dynamic_race

theorem signal_race_foreign_epoch_does_not_consume_current_budget : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in entryCount { e0 with
      entries := [⟨99, .first, .first, .frame 0, 89⟩] } 90 .first = 0 ∧
    effectCount { n0 with
      actions := [⟨99, .handler .first .first, .onceEffect .primary, 89⟩] } 90 .first .primary = 0
) :=
by exact CWE.SignalRaceExamples.foreign_epoch_does_not_consume_current_budget

theorem signal_race_unknown_signal_retains_error_and_suffix : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (perform reference [.deliver 9, .run 0] (initial reference)).error = some .unknownSignal ∧
    (perform reference [.deliver 9, .run 0] (initial reference)).remaining = [.run 0] ∧
    (perform reference [.deliver 9, .run 0] (initial reference)).state.entries = [] ∧
    (perform reference [.deliver 9, .run 0] (initial reference)).state.trace = [(0, .deliver 9, .error .unknownSignal)]
) :=
by exact CWE.SignalRaceExamples.unknown_signal_retains_error_and_suffix

theorem signal_race_wrong_activation_does_not_execute_code : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (perform reference [.run 99, .run 0] (initial reference)).error = some .wrongActivation ∧
    (perform reference [.run 99, .run 0] (initial reference)).state.actions = [] ∧
    (perform reference [.run 99, .run 0] (initial reference)).remaining = [.run 0]
) :=
by exact CWE.SignalRaceExamples.wrong_activation_does_not_execute_code

theorem signal_race_late_failure_retains_actual_effect_and_history : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).error = some .unsupportedPrimitive ∧
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state.primary = 1 ∧
    effectCount (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state 90 .first .primary = 1 ∧
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state.trace.length = 3 ∧
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).remaining = [.run 1]
) :=
by exact CWE.SignalRaceExamples.late_failure_retains_actual_effect_and_history

theorem signal_race_observation_without_signal_does_not_exclude_capability : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (execute reference [.run 0, .run 0] (initial reference)).entries = [] ∧
    (execute reference [.run 0, .run 0] (initial reference)).working = [] ∧
    SignalHandlerRace (execution reference) (timing reference) (control reference) (cardinality reference) (initial reference)
) :=
by exact CWE.SignalRaceExamples.observation_without_signal_does_not_exclude_capability

theorem signal_race_refused_jump_is_not_actual_transfer : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step rejectedJump rejectedJumpBefore (.run 1)).failure = some .unknownContinuation ∧
    (step rejectedJump rejectedJumpBefore (.run 1)).transfers = [] ∧
    (step rejectedJump rejectedJumpBefore (.run 1)).actions = [] ∧
    ¬ (control rejectedJump).transfers rejectedJumpBefore (.run 1) (step rejectedJump rejectedJumpBefore (.run 1)) .first 1 (.frame 99)
) :=
by exact CWE.SignalRaceExamples.refused_jump_is_not_actual_transfer

theorem signal_race_unregistered_signal_is_audited : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).error = some .unregisteredSignal ∧
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).state.entries = [] ∧
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).state.trace = [(0, .deliver 0, .error .unregisteredSignal)] ∧
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).remaining = [.run 0]
) :=
by exact CWE.SignalRaceExamples.unregistered_signal_is_audited

theorem signal_race_all_prior_trace_preserved : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in ∀ (config : CWE.SignalRaceRuntime.Config) (state : CWE.SignalRaceRuntime.Machine) (event : CWE.SignalRaceRuntime.Event), ∃ suffix, (step config state event).trace = state.trace ++ suffix
) :=
by intro config state event; exact CWE.SignalRaceExamples.all_prior_trace_preserved config state event

theorem signal_race_every_halted_step_retains_actual_state : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in ∀ (config : CWE.SignalRaceRuntime.Config) (state : CWE.SignalRaceRuntime.Machine) (event : CWE.SignalRaceRuntime.Event) (reason : CWE.SignalRaceRuntime.Failure), state.failure = some reason → step config state event = state
) :=
by intro config state event reason halted; exact CWE.SignalRaceExamples.every_halted_step_retains_actual_state config state event reason halted

theorem signal_race_independent_paths_do_not_form_one_history : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in ∀ (final : CWE.SignalRaceRuntime.Machine), ¬ TransitionSystem.History.Valid (Step effectOnce) n0 incompatibleHistory final
) :=
by intro final; exact CWE.SignalRaceExamples.independent_paths_do_not_form_one_history final

theorem case_828_nested_effect_repetition_and_race : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerAsyncUnsafe (codeView effectOnce) .first ∧ SignalHandlerRace (execution effectOnce) (timing effectOnce) (control effectOnce) (cardinality effectOnce) (initial effectOnce)
) :=
CWE.SignalRaceExamples.nested_effect_async_unsafe_and_race

theorem signal_handler_metadata_reentry_at_suspended_operation : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in ∀ resource : Resource,
  let config := metadataHandler resource
  let entered := execute config [.run 0, .deliver 0] (initial config)
  let after := step config entered (.run 1)
  SignalHandlerNonReentrantCall (codeView config) .first ∧
  (execution config).executing entered .first 1 ∧ (execution config).suspended entered 1 (.frame 0) ∧
  (timing config).sensitiveWork entered (.frame 0) .primary .stableResource ∧
  after.read resource = entered.read resource + 1 ∧
  match resource with
  | .primary => after.failure = some .nonReentrantEntry
  | .secondary => after.failure = none ∧ after.primary = entered.primary
) :=
CWE.SignalRaceExamples.metadata_reentry_at_suspended_operation

end VulnologyTests.Proofs.SignalRaceExamples
