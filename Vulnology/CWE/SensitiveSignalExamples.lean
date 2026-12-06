import Vulnology.CWE.SensitiveSignalEntry
import Vulnology.CWE.SignalRaceCodeView

namespace CWE.SensitiveSignalExamples

open SignalRaceRuntime SensitiveSignalRuntime

theorem incoming_body_need_not_have_executed :
    incomingEntered.actions = firstBusy.actions ∧ incomingEntered.observations = [] ∧
    incomingEntered.primary = 1 ∧ incomingEntered.failure = none ∧
    DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product) :=
  ⟨rfl, rfl, rfl, rfl, unprevented_handler_entry_window⟩

abbrev aliasProduct : Config := { product with
  secondSignal := some .first }
abbrev aliasBusy : Machine := execute aliasProduct [.deliver 0, .run 1] (initial aliasProduct)

theorem alias_body_capability : HandlerCanExecute aliasProduct .first (.beginShared .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 0]) (invocation := 1)
  all_goals decide

theorem same_function_two_signals_window :
    DangerousSignalHandlerNotDisabled (execution aliasProduct) (interpretation aliasProduct) (initial aliasProduct) := by
  refine ⟨[], initial aliasProduct, .deliver 0, step aliasProduct (initial aliasProduct) (.deliver 0), [.run 1], aliasBusy,
    .deliver 1, step aliasProduct aliasBusy (.deliver 1), .first, .first, .first, .second, 1, 2,
    .frame 0, .frame 1, .data .primary, 90, .nil _, rfl, trivial, trivial, ?_, .cons rfl (.nil _), ?_, rfl,
    ⟨rfl, capability_establishes_resource_use alias_body_capability rfl,
      capability_establishes_resource_use alias_body_capability rfl⟩,
    ⟨rfl, ?_, Or.inr alias_body_capability⟩, trivial, trivial, by decide, rfl, ?_, ?_⟩
  all_goals decide

theorem same_signal_reentry_window :
    DangerousSignalHandlerNotDisabled (execution aliasProduct) (interpretation aliasProduct) (initial aliasProduct) := by
  refine ⟨[], initial aliasProduct, .deliver 0, step aliasProduct (initial aliasProduct) (.deliver 0), [.run 1], aliasBusy,
    .deliver 0, step aliasProduct aliasBusy (.deliver 0), .first, .first, .first, .first, 1, 2,
    .frame 0, .frame 1, .data .primary, 90, .nil _, rfl, trivial, trivial, ?_, .cons rfl (.nil _), ?_, rfl,
    ⟨rfl, capability_establishes_resource_use alias_body_capability rfl,
      capability_establishes_resource_use alias_body_capability rfl⟩,
    ⟨rfl, ?_, Or.inr alias_body_capability⟩, trivial, trivial, by decide, rfl, ?_, ?_⟩
  all_goals decide

theorem original_can_be_suspended_below_another_handler :
    DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product) := by
  let active := execute product [.deliver 0, .run 1, .deliver 1] (initial product)
  refine ⟨[], initial product, .deliver 0, firstEntered, [.run 1, .deliver 1], active,
    .deliver 1, step product active (.deliver 1), .first, .second, .first, .second, 1, 3,
    .frame 0, .frame 2, .data .primary, 90, .nil _, rfl, trivial, trivial, ?_, .cons rfl (.cons rfl (.nil _)), ?_, rfl,
    shared_resource_is_same_actual_data, ⟨rfl, ?_, Or.inl second_body_really_uses_shared_data⟩,
    trivial, trivial, by decide, rfl, ?_, ?_⟩
  all_goals decide

theorem quiet_observation_still_has_alternative_window :
    firstBusy.entries.length = 1 ∧ firstBusy.observations = [] ∧
    DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product) :=
  ⟨rfl, rfl, unprevented_handler_entry_window⟩

theorem necessary_middle_protected_for_all_schedules :
    ¬ DangerousSignalHandlerNotDisabled (execution protectedProgram) (interpretation protectedProgram) (initial protectedProgram) :=
  protected_program_excludes_432

abbrev safePrefix : Machine := step protectedProgram (initial protectedProgram) (.deliver 0)
abbrev safeMiddle : Machine := execute protectedProgram [.deliver 0, .run 1, .run 1, .run 1] (initial protectedProgram)
abbrev safeSuffix : Machine := execute protectedProgram [.deliver 0, .run 1, .run 1, .run 1, .run 1, .run 1] (initial protectedProgram)

theorem safe_prefix_allows_actual_nested_entry :
    (execution protectedProgram).delivers safePrefix (.deliver 1) (step protectedProgram safePrefix (.deliver 1)) .second .second 2 (.frame 1) ∧
    ¬ (interpretation protectedProgram).entryWhileSensitive safePrefix (.deliver 1)
      (step protectedProgram safePrefix (.deliver 1)) .first 1 .second 2 (.data .primary) 90 := by
  decide

theorem sensitive_middle_blocks_before_entry :
    safeMiddle.masked = true ∧ safeMiddle.working = [⟨.frame 1, .primary⟩] ∧
    (step protectedProgram safeMiddle (.deliver 1)).entries = safeMiddle.entries ∧
    (step protectedProgram safeMiddle (.deliver 1)).trace = safeMiddle.trace ++ [(4, .deliver 1, .blocked)] ∧
    ¬ (execution protectedProgram).delivers safeMiddle (.deliver 1)
      (step protectedProgram safeMiddle (.deliver 1)) .second .second 2 (.frame 1) := ⟨rfl, rfl, rfl, rfl, by decide⟩

theorem safe_suffix_allows_entry_before_original_returns :
    running safeSuffix .first 1 ∧ safeSuffix.masked = false ∧ safeSuffix.working = [] ∧
    (execution protectedProgram).delivers safeSuffix (.deliver 1) (step protectedProgram safeSuffix (.deliver 1)) .second .second 2 (.frame 1) ∧
    ¬ (interpretation protectedProgram).entryWhileSensitive safeSuffix (.deliver 1)
      (step protectedProgram safeSuffix (.deliver 1)) .first 1 .second 2 (.data .primary) 90 := by
  decide

abbrev entryGuard : Config := { aliasProduct with
  firstEntry := .guardOnce }
abbrev guardBusy : Machine := execute entryGuard [.deliver 0, .run 1] (initial entryGuard)

theorem entry_guard_is_a_distinct_prevention_mechanism :
    guardBusy.masked = false ∧
    (step entryGuard guardBusy (.deliver 1)).entries = guardBusy.entries ∧
    (step entryGuard guardBusy (.deliver 1)).failure = none ∧
    ¬ (execution entryGuard).delivers guardBusy (.deliver 1) (step entryGuard guardBusy (.deliver 1)) .first .second 2 (.frame 1) :=
  ⟨rfl, rfl, rfl, by decide⟩

abbrev returned : Machine := execute product [.deliver 0, .run 1, .run 1, .run 1] (initial product)

theorem completed_original_cannot_borrow_old_entry :
    returned.entries.length = 1 ∧ ¬ running returned .first 1 ∧
    (execution product).delivers returned (.deliver 1) (step product returned (.deliver 1)) .second .second 2 (.frame 0) ∧
    ¬ (interpretation product).entryWhileSensitive returned (.deliver 1) (step product returned (.deliver 1))
      .first 1 .second 2 (.data .primary) 90 := by decide

theorem resource_scope_and_activation_stay_bound :
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .first 99 .second 2 (.data .primary) 90 ∧
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .second 1 .second 2 (.data .primary) 90 ∧
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .first 1 .second 2 (.data .secondary) 90 ∧
    ¬ (interpretation product).entryWhileSensitive firstBusy (.deliver 1) incomingEntered .first 1 .second 2 (.data .primary) 89 := by decide

theorem coarse_transition_cannot_exit_window_then_borrow_it :
    ¬ entryWhileSensitive product firstBusy (.deliver 1)
      { incomingEntered with working := [] } .first 1 .second 2 (.data .primary) 90 := by decide

theorem late_failure_retains_real_entries_effects_and_suffix :
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).error = some .unsupportedPrimitive ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).state.entries.length = 2 ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).state.primary = 1 ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).state.trace.length = 4 ∧
    (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9, .run 2] (initial product)).remaining = [.run 2] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

abbrev noSignals : Config := { product with
  firstSignal := none
  secondSignal := none }

theorem static_nonreentrant_code_does_not_establish_432 :
    SignalHandlerNonReentrantCall (codeView noSignals) .first ∧
    ¬ DangerousSignalHandlerNotDisabled (execution noSignals) (interpretation noSignals) (initial noSignals) := by
  refine ⟨⟨trivial, trivial, .beginShared .primary, .metadataManager, List.Mem.head _, ⟨rfl, Or.inl rfl⟩, rfl⟩, ?_⟩
  apply absent_registrations_excludes_432
  intro signal; cases signal <;> rfl

theorem static_async_unsafe_code_does_not_establish_432 :
    SignalHandlerAsyncUnsafe (codeView noSignals) .second ∧
    ¬ DangerousSignalHandlerNotDisabled (execution noSignals) (interpretation noSignals) (initial noSignals) := by
  refine ⟨⟨trivial, trivial, .observe .primary, List.Mem.head _, Or.inl (Or.inr (Or.inl trivial))⟩, ?_⟩
  apply absent_registrations_excludes_432
  intro signal; cases signal <;> rfl

abbrev pureProduct : Config := { product with
  firstCode := [.localAction, .returnToCaller]
  secondCode := [.localAction, .returnToCaller]
  secondSignal := some .first }

theorem local_multiple_signal_handler_is_safe_for_all_schedules :
    MultipleSignalsSameHandler (codeView pureProduct) .first ∧
    ¬ DangerousSignalHandlerNotDisabled (execution pureProduct) (interpretation pureProduct) (initial pureProduct) := by
  refine ⟨⟨trivial, trivial, .first, .second, by decide, rfl, rfl⟩, ?_⟩
  apply local_program_excludes_432
  · intro operation member; cases member
  · intro handler operation member
    cases handler <;> simp_all [Config.code, pureProduct]

abbrev atomicProduct : Config := { product with
  firstCode := [.atomic .primary, .returnToCaller]
  secondCode := [.atomic .primary, .returnToCaller] }
abbrev atomicOriginal : Machine := execute atomicProduct [.deliver 0, .run 1] (initial atomicProduct)

theorem atomic_first_capability : HandlerCanExecute atomicProduct .first (.atomic .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 0]) (invocation := 1)
  all_goals decide

theorem atomic_second_capability : HandlerCanExecute atomicProduct .second (.atomic .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 1]) (invocation := 1)
  all_goals decide

theorem actual_mutable_sharing_does_not_create_exclusion_obligation :
    (interpretation atomicProduct).sharedState .first .second (.data .primary) 90 ∧
    atomicOriginal.primary = 1 ∧
    ¬ entryWhileSensitive atomicProduct atomicOriginal (.deliver 1)
      (step atomicProduct atomicOriginal (.deliver 1)) .first 1 .second 2 (.data .primary) 90 := by
  exact ⟨⟨rfl, capability_establishes_resource_use atomic_first_capability rfl,
    capability_establishes_resource_use atomic_second_capability rfl⟩, rfl, by decide⟩

abbrev flagsProduct : Config := { product with
  firstCode := [.setFlag .primary, .returnToCaller]
  secondCode := [.setFlag .primary, .returnToCaller] }

theorem idempotent_flag_first_capability : HandlerCanExecute flagsProduct .first (.setFlag .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 0]) (invocation := 1)
  all_goals decide

theorem idempotent_flag_second_capability : HandlerCanExecute flagsProduct .second (.setFlag .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 1]) (invocation := 1)
  all_goals decide

theorem shared_idempotent_flag_is_a_distinct_safe_location :
    (interpretation flagsProduct).sharedState .first .second (.flag .primary) 90 ∧
    ¬ entryWhileSensitive flagsProduct (initial flagsProduct) (.deliver 1)
      (step flagsProduct (initial flagsProduct) (.deliver 1)) .first 1 .second 2 (.flag .primary) 90 :=
  ⟨⟨rfl, capability_establishes_resource_use idempotent_flag_first_capability rfl,
    capability_establishes_resource_use idempotent_flag_second_capability rfl⟩, by decide⟩

abbrev regularCritical : Config := { product with
  regularCode := [.beginShared .primary]
  firstCode := [.observe .primary, .returnToCaller] }
abbrev regularSensitive : Machine := step regularCritical (initial regularCritical) (.run 0)

theorem regular_code_cannot_lend_original_handler_identity :
    regularSensitive.working = [⟨.frame 0, .primary⟩] ∧
    ¬ running regularSensitive .first 0 ∧
    ¬ entryWhileSensitive regularCritical regularSensitive (.deliver 0)
      (step regularCritical regularSensitive (.deliver 0)) .first 0 .first 1 (.data .primary) 90 :=
  ⟨rfl, by decide, by decide⟩

theorem unknown_and_unregistered_signals_are_distinct_and_audited :
    (perform product [.deliver 9, .run 0] (initial product)).error = some .unknownSignal ∧
    (perform noSignals [.deliver 0, .run 0] (initial noSignals)).error = some .unregisteredSignal ∧
    (perform product [.deliver 9, .run 0] (initial product)).state.entries = [] ∧
    (perform noSignals [.deliver 0, .run 0] (initial noSignals)).state.entries = [] ∧
    (perform product [.deliver 9, .run 0] (initial product)).remaining = [.run 0] ∧
    (perform noSignals [.deliver 0, .run 0] (initial noSignals)).remaining = [.run 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem all_original_audit_is_preserved (config state event) :
    ∃ suffix, (step config state event).trace = state.trace ++ suffix := step_preserves_history config state event

theorem all_halted_states_are_retained (config state event reason) (halted : state.failure = some reason) :
    step config state event = state := halted_step_preserves_actual_state config state event reason halted

abbrev laterUse : Config := { product with
  firstCode := [.localAction, .beginShared .primary, .finishShared .primary, .returnToCaller] }

theorem source_capability_includes_later_body_position :
    HandlerCanExecute laterUse .first (.beginShared .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 0, .run 1]) (invocation := 1)
  all_goals decide

abbrev deadSuffix : Config := { product with
  firstCode := [.unsupported 9, .beginShared .primary, .returnToCaller] }

theorem unsupported_prefix_does_not_execute_shared_suffix :
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).error = some .unsupportedPrimitive ∧
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).state.actions = [] ∧
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).state.working = [] ∧
    (perform deadSuffix [.deliver 0, .run 1, .run 1] (initial deadSuffix)).remaining = [.run 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

end CWE.SensitiveSignalExamples
