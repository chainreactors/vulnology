import VulnologyExamples.SensitiveSignalExamples

namespace VulnologyTests.Proofs.SensitiveSignalExamples

theorem sensitive_signal_first_body_really_uses_shared_data : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute product .first (.beginShared .primary)
) :=
by exact CWE.SensitiveSignalExamples.first_body_really_uses_shared_data

theorem sensitive_signal_second_body_really_uses_shared_data : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute product .second (.observe .primary)
) :=
by exact CWE.SensitiveSignalExamples.second_body_really_uses_shared_data

theorem sensitive_signal_shared_resource_is_same_actual_data : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (interpretation product).sharedState .first .second (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.shared_resource_is_same_actual_data

theorem sensitive_signal_unprevented_handler_entry_window : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product)
) :=
by exact CWE.SensitiveSignalExamples.unprevented_handler_entry_window

theorem sensitive_signal_incoming_body_need_not_have_executed : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in incomingEntered.actions = firstBusy.actions ∧ incomingEntered.observations = [] ∧
    incomingEntered.primary = 1 ∧ incomingEntered.failure = none ∧
    DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product)
) :=
by exact CWE.SensitiveSignalExamples.incoming_body_need_not_have_executed

theorem sensitive_signal_alias_body_capability : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute aliasProduct .first (.beginShared .primary)
) :=
by exact CWE.SensitiveSignalExamples.alias_body_capability

theorem sensitive_signal_same_function_two_signals_window : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution aliasProduct) (interpretation aliasProduct) (initial aliasProduct)
) :=
by exact CWE.SensitiveSignalExamples.same_function_two_signals_window

theorem sensitive_signal_same_signal_reentry_window : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution aliasProduct) (interpretation aliasProduct) (initial aliasProduct)
) :=
by exact CWE.SensitiveSignalExamples.same_signal_reentry_window

theorem sensitive_signal_original_can_be_suspended_below_another_handler : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product)
) :=
by exact CWE.SensitiveSignalExamples.original_can_be_suspended_below_another_handler

theorem sensitive_signal_quiet_observation_still_has_alternative_window : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in firstBusy.entries.length = 1 ∧ firstBusy.observations = [] ∧
    DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product)
) :=
by exact CWE.SensitiveSignalExamples.quiet_observation_still_has_alternative_window

theorem sensitive_signal_necessary_middle_protected_for_all_schedules : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in ¬ DangerousSignalHandlerNotDisabled (execution protectedProgram) (interpretation protectedProgram) (initial protectedProgram)
) :=
by exact CWE.SensitiveSignalExamples.necessary_middle_protected_for_all_schedules

theorem sensitive_signal_safe_prefix_allows_actual_nested_entry : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (execution protectedProgram).delivers safePrefix (.deliver 1) (step protectedProgram safePrefix (.deliver 1)) .second .second 2 (.frame 1) ∧
    ¬ (interpretation protectedProgram).entryWhileSensitive safePrefix (.deliver 1)
      (step protectedProgram safePrefix (.deliver 1)) .first 1 .second 2 (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.safe_prefix_allows_actual_nested_entry

theorem sensitive_signal_sensitive_middle_blocks_before_entry : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in safeMiddle.masked = true ∧ safeMiddle.working = [⟨.frame 1, .primary⟩] ∧
    (step protectedProgram safeMiddle (.deliver 1)).entries = safeMiddle.entries ∧
    (step protectedProgram safeMiddle (.deliver 1)).trace = safeMiddle.trace ++ [(4, .deliver 1, .blocked)] ∧
    ¬ (execution protectedProgram).delivers safeMiddle (.deliver 1)
      (step protectedProgram safeMiddle (.deliver 1)) .second .second 2 (.frame 1)
) :=
by exact CWE.SensitiveSignalExamples.sensitive_middle_blocks_before_entry

theorem sensitive_signal_safe_suffix_allows_entry_before_original_returns : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in running safeSuffix .first 1 ∧ safeSuffix.masked = false ∧ safeSuffix.working = [] ∧
    (execution protectedProgram).delivers safeSuffix (.deliver 1) (step protectedProgram safeSuffix (.deliver 1)) .second .second 2 (.frame 1) ∧
    ¬ (interpretation protectedProgram).entryWhileSensitive safeSuffix (.deliver 1)
      (step protectedProgram safeSuffix (.deliver 1)) .first 1 .second 2 (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.safe_suffix_allows_entry_before_original_returns

theorem sensitive_signal_entry_guard_is_a_distinct_prevention_mechanism : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in guardBusy.masked = false ∧
    (step entryGuard guardBusy (.deliver 1)).entries = guardBusy.entries ∧
    (step entryGuard guardBusy (.deliver 1)).failure = none ∧
    ¬ (execution entryGuard).delivers guardBusy (.deliver 1) (step entryGuard guardBusy (.deliver 1)) .first .second 2 (.frame 1)
) :=
by exact CWE.SensitiveSignalExamples.entry_guard_is_a_distinct_prevention_mechanism

theorem sensitive_signal_completed_original_cannot_borrow_old_entry : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in returned.entries.length = 1 ∧ ¬ running returned .first 1 ∧
    (execution product).delivers returned (.deliver 1) (step product returned (.deliver 1)) .second .second 2 (.frame 0) ∧
    ¬ (interpretation product).entryWhileSensitive returned (.deliver 1) (step product returned (.deliver 1))
      .first 1 .second 2 (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.completed_original_cannot_borrow_old_entry

theorem sensitive_signal_resource_scope_and_activation_stay_bound : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .first 99 .second 2 (.data .primary) 90 ∧
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .second 1 .second 2 (.data .primary) 90 ∧
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .first 1 .second 2 (.data .secondary) 90 ∧
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .first 1 .second 2 (.data .primary) 89
) :=
by exact CWE.SensitiveSignalExamples.resource_scope_and_activation_stay_bound

theorem sensitive_signal_coarse_transition_cannot_exit_window_then_borrow_it : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in ¬ entryWhileSensitive product firstBusy (.deliver 1)
      { incomingEntered with working := [] } .first 1 .second 2 (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.coarse_transition_cannot_exit_window_then_borrow_it

theorem sensitive_signal_late_failure_retains_real_entries_effects_and_suffix : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).error = some .unsupportedPrimitive ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).state.entries.length = 2 ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).state.primary = 1 ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).state.trace.length = 4 ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).remaining = [.run 2]
) :=
by exact CWE.SensitiveSignalExamples.late_failure_retains_real_entries_effects_and_suffix

theorem sensitive_signal_static_nonreentrant_code_does_not_establish_432 : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in SignalHandlerNonReentrantCall (codeView noSignals) .first ∧
    ¬ DangerousSignalHandlerNotDisabled (execution noSignals) (interpretation noSignals) (initial noSignals)
) :=
by exact CWE.SensitiveSignalExamples.static_nonreentrant_code_does_not_establish_432

theorem sensitive_signal_static_async_unsafe_code_does_not_establish_432 : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in SignalHandlerAsyncUnsafe (codeView noSignals) .second ∧
    ¬ DangerousSignalHandlerNotDisabled (execution noSignals) (interpretation noSignals) (initial noSignals)
) :=
by exact CWE.SensitiveSignalExamples.static_async_unsafe_code_does_not_establish_432

theorem sensitive_signal_local_multiple_signal_handler_is_safe_for_all_schedules : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in MultipleSignalsSameHandler (codeView pureProduct) .first ∧
    ¬ DangerousSignalHandlerNotDisabled (execution pureProduct) (interpretation pureProduct) (initial pureProduct)
) :=
by exact CWE.SensitiveSignalExamples.local_multiple_signal_handler_is_safe_for_all_schedules

theorem sensitive_signal_atomic_first_capability : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute atomicProduct .first (.atomic .primary)
) :=
by exact CWE.SensitiveSignalExamples.atomic_first_capability

theorem sensitive_signal_atomic_second_capability : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute atomicProduct .second (.atomic .primary)
) :=
by exact CWE.SensitiveSignalExamples.atomic_second_capability

theorem sensitive_signal_actual_mutable_sharing_does_not_create_exclusion_obligation : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (interpretation atomicProduct).sharedState .first .second (.data .primary) 90 ∧
    atomicOriginal.primary = 1 ∧
    ¬ entryWhileSensitive atomicProduct atomicOriginal (.deliver 1)
      (step atomicProduct atomicOriginal (.deliver 1)) .first 1 .second 2 (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.actual_mutable_sharing_does_not_create_exclusion_obligation

theorem sensitive_signal_idempotent_flag_first_capability : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute flagsProduct .first (.setFlag .primary)
) :=
by exact CWE.SensitiveSignalExamples.idempotent_flag_first_capability

theorem sensitive_signal_idempotent_flag_second_capability : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute flagsProduct .second (.setFlag .primary)
) :=
by exact CWE.SensitiveSignalExamples.idempotent_flag_second_capability

theorem sensitive_signal_shared_idempotent_flag_is_a_distinct_safe_location : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (interpretation flagsProduct).sharedState .first .second (.flag .primary) 90 ∧
    ¬ entryWhileSensitive flagsProduct (initial flagsProduct) (.deliver 1)
      (step flagsProduct (initial flagsProduct) (.deliver 1)) .first 1 .second 2 (.flag .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.shared_idempotent_flag_is_a_distinct_safe_location

theorem sensitive_signal_regular_code_cannot_lend_original_handler_identity : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in regularSensitive.working = [⟨.frame 0, .primary⟩] ∧
    ¬ running regularSensitive .first 0 ∧
    ¬ entryWhileSensitive regularCritical regularSensitive (.deliver 0)
      (step regularCritical regularSensitive (.deliver 0)) .first 0 .first 1 (.data .primary) 90
) :=
by exact CWE.SensitiveSignalExamples.regular_code_cannot_lend_original_handler_identity

theorem sensitive_signal_unknown_and_unregistered_signals_are_distinct_and_audited : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (perform product [.deliver 9, .run 0] (initial product)).error = some .unknownSignal ∧
    (perform noSignals [.deliver 0, .run 0] (initial noSignals)).error = some .unregisteredSignal ∧
    (perform product [.deliver 9, .run 0] (initial product)).state.entries = [] ∧
    (perform noSignals [.deliver 0, .run 0] (initial noSignals)).state.entries = [] ∧
    (perform product [.deliver 9, .run 0] (initial product)).remaining = [.run 0] ∧
    (perform noSignals [.deliver 0, .run 0] (initial noSignals)).remaining = [.run 0]
) :=
by exact CWE.SensitiveSignalExamples.unknown_and_unregistered_signals_are_distinct_and_audited

theorem sensitive_signal_source_capability_includes_later_body_position : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute laterUse .first (.beginShared .primary)
) :=
by exact CWE.SensitiveSignalExamples.source_capability_includes_later_body_position

theorem sensitive_signal_unsupported_prefix_does_not_execute_shared_suffix : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).error = some .unsupportedPrimitive ∧
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).state.actions = [] ∧
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).state.working = [] ∧
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).remaining = [.run 1]
) :=
by exact CWE.SensitiveSignalExamples.unsupported_prefix_does_not_execute_shared_suffix

theorem sensitive_signal_all_original_audit_is_preserved : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in ∀ (config : CWE.SignalRaceRuntime.Config) (state : CWE.SignalRaceRuntime.Machine) (event : CWE.SignalRaceRuntime.Event), ∃ suffix, (step config state event).trace = state.trace ++ suffix
) :=
by intro config state event; exact CWE.SensitiveSignalExamples.all_original_audit_is_preserved config state event

theorem sensitive_signal_all_halted_states_are_retained : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in ∀ (config : CWE.SignalRaceRuntime.Config) (state : CWE.SignalRaceRuntime.Machine) (event : CWE.SignalRaceRuntime.Event) (reason : CWE.SignalRaceRuntime.Failure), state.failure = some reason → step config state event = state
) :=
by intro config state event reason halted; exact CWE.SensitiveSignalExamples.all_halted_states_are_retained config state event reason halted

end VulnologyTests.Proofs.SensitiveSignalExamples
