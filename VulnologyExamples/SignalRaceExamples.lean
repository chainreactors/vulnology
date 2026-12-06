import Vulnology.CWE.SignalSequenceRace

namespace CWE.SignalRaceExamples

open SignalRaceRuntime

abbrev reference : Config :=
  ⟨90, some .first, some .second,
    [.observe .primary, .returnToCaller], [.observe .primary, .returnToCaller],
    [.beginShared .primary, .finishShared .primary],
    .unrestricted, .unrestricted, none, none, .mustResume⟩
abbrev regularBusy : Machine := step reference (initial reference) (.run 0)
abbrev regularEntered : Machine := step reference regularBusy (.deliver 0)

theorem regular_interrupted_observation :
    SignalTimingRace (execution reference) (timing reference) (initial reference) := by
  refine ⟨[.run 0], regularBusy, .deliver 0, regularEntered, [], regularEntered,
    .run 1, step reference regularEntered (.run 1), .first, .first, 1, .frame 0, .primary, .stableResource,
    RaceExecution.execute_runs _ _ _, rfl, trivial, trivial, ?_, .nil _, ?_, ?_, ?_, rfl, ?_, ?_⟩
  all_goals decide

theorem temporary_inconsistency_precedes_signal :
    regularBusy.primary = 1 ∧ busy regularBusy .primary = true ∧
    (step reference regularEntered (.run 1)).observations = [⟨1, .primary, 1⟩] ∧
    (step reference regularEntered (.run 1)).failure = some .inconsistentObservation := ⟨rfl, rfl, rfl, rfl⟩

abbrev nested : Config := { reference with
  regularCode := []
  firstCode := [.beginShared .primary, .finishShared .primary, .returnToCaller] }
abbrev outer : Machine := step nested (initial nested) (.deliver 0)
abbrev outerBusy : Machine := step nested outer (.run 1)
abbrev inner : Machine := step nested outerBusy (.deliver 1)

theorem handler_interrupted_by_other_handler :
    SignalTimingRace (execution nested) (timing nested) (initial nested) := by
  refine ⟨[.deliver 0, .run 1], outerBusy, .deliver 1, inner, [], inner,
    .run 2, step nested inner (.run 2), .second, .second, 2, .frame 1, .primary, .stableResource,
    RaceExecution.execute_runs _ _ _, rfl, trivial, trivial, ?_, .nil _, ?_, ?_, ?_, rfl, ?_, ?_⟩
  all_goals decide

abbrev reentrant : Config := { nested with
  secondSignal := some .first }
abbrev reentrantBusy : Machine := execute reentrant [.deliver 0, .run 1] (initial reentrant)
abbrev reentrantInner : Machine := step reentrant reentrantBusy (.deliver 1)

theorem same_handler_two_signals_reenter :
    SignalTimingRace (execution reentrant) (timing reentrant) (initial reentrant) := by
  refine ⟨[.deliver 0, .run 1], reentrantBusy, .deliver 1, reentrantInner, [], reentrantInner,
    .run 2, step reentrant reentrantInner (.run 2), .first, .second, 2, .frame 1, .primary, .stableResource,
    RaceExecution.execute_runs _ _ _, rfl, trivial, trivial, ?_, .nil _, ?_, ?_, ?_, rfl, ?_, ?_⟩
  all_goals decide

abbrev escaping : Config := { reference with
  regularCode := []
  firstCode := [.jump (.escape 7)] }
abbrev escapeEntered : Machine := step escaping (initial escaping) (.deliver 0)

theorem actual_nonlocal_transfer_violates_return :
    SignalReturnRace (execution escaping) (control escaping) (initial escaping) := by
  refine ⟨[], initial escaping, .deliver 0, escapeEntered, [], escapeEntered,
    .run 1, step escaping escapeEntered (.run 1), .first, .first, 1, .frame 0, .escape 7,
    .nil _, rfl, trivial, trivial, ?_, .nil _, ?_, ?_, rfl, rfl, ?_, ?_⟩
  all_goals decide

theorem nonlocal_error_retains_actual_destination :
    (step escaping escapeEntered (.run 1)).escaped = some 7 ∧
    (step escaping escapeEntered (.run 1)).frames = [] ∧
    (step escaping escapeEntered (.run 1)).transfers = [⟨1, .escape 7⟩] ∧
    (step escaping escapeEntered (.run 1)).failure = some .returnContractViolation := ⟨rfl, rfl, rfl, rfl⟩

abbrev permittedEscape : Config := { escaping with
  returnPolicy := .mayEscape }

theorem approved_nonlocal_transfer_is_not_return_race :
    ¬ SignalReturnRace (execution permittedEscape) (control permittedEscape) (initial permittedEscape) := by
  apply no_return_requirement_excludes_returnRace
  intro interrupted
  change ReturnPolicy.mayEscape ≠ ReturnPolicy.mustResume
  decide

abbrev entryOnce : Config := { reference with
  regularCode := []
  firstCode := [.onceEffect .primary, .returnToCaller]
  firstEntry := .assertOnce }
abbrev e0 : Machine := initial entryOnce
abbrev e1 : Machine := step entryOnce e0 (.deliver 0)
abbrev e2 : Machine := step entryOnce e1 (.run 1)
abbrev e3 : Machine := step entryOnce e2 (.run 1)
abbrev e4 : Machine := step entryOnce e3 (.deliver 0)
abbrev entryHistory : List (TransitionSystem.History.Move Machine Event) :=
  [⟨e0, .deliver 0, e1⟩, ⟨e1, .run 1, e2⟩, ⟨e2, .run 1, e3⟩, ⟨e3, .deliver 0, e4⟩]

theorem sequential_single_signal_entry_once :
    SignalCardinalityRace (execution entryOnce) (cardinality entryOnce) e0 := by
  refine ⟨entryHistory, e4, .first, .first, .first, 1, 2, .frame 0, .frame 0, 90, .handlerEntry,
    .cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil _)))), trivial, trivial, ?_, by decide, ?_, ?_⟩
  · decide
  · refine .entry (earlier := []) (later := [⟨e1, .run 1, e2⟩, ⟨e2, .run 1, e3⟩, ⟨e3, .deliver 0, e4⟩]) rfl ?_ ?_
    all_goals decide
  · refine .entry (earlier := [⟨e0, .deliver 0, e1⟩, ⟨e1, .run 1, e2⟩, ⟨e2, .run 1, e3⟩]) (later := []) rfl ?_ ?_
    all_goals decide

theorem second_entry_needs_no_second_effect :
    e4.failure = some .entryLimitExceeded ∧ entryCount e4 90 .first = 2 ∧
    effectCount e4 90 .first .primary = 1 ∧ e4.frames.head?.map Frame.activation = some 2 ∧
    (perform entryOnce [.deliver 0, .run 1, .run 1, .deliver 0, .run 2] e0).remaining = [.run 2] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

abbrev effectOnce : Config := { reference with
  regularCode := []
  firstCode := [.onceEffect .primary, .returnToCaller]
  firstOnceEffect := some .primary
  secondSignal := some .first }
abbrev n0 : Machine := initial effectOnce
abbrev n1 : Machine := step effectOnce n0 (.deliver 0)
abbrev n2 : Machine := step effectOnce n1 (.deliver 1)
abbrev n3 : Machine := step effectOnce n2 (.run 2)
abbrev n4 : Machine := step effectOnce n3 (.run 2)
abbrev n5 : Machine := step effectOnce n4 (.run 1)
abbrev nestedEffectHistory : List (TransitionSystem.History.Move Machine Event) :=
  [⟨n0, .deliver 0, n1⟩, ⟨n1, .deliver 1, n2⟩, ⟨n2, .run 2, n3⟩, ⟨n3, .run 2, n4⟩, ⟨n4, .run 1, n5⟩]

theorem nested_effect_repeats : canRepeatSequence effectOnce .first (.onceEffect .primary) := by
  refine ⟨nestedEffectHistory, n5, 1, 2,
    .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil _))))), by decide, ?_, ?_⟩
  · refine ⟨[], [⟨n1, .deliver 1, n2⟩, ⟨n2, .run 2, n3⟩, ⟨n3, .run 2, n4⟩], [],
      n0, .deliver 0, n1, n4, .run 1, n5, .first, .frame 0, rfl, ?_, ?_, ?_⟩
    all_goals decide
  · refine ⟨[⟨n0, .deliver 0, n1⟩], [], [⟨n3, .run 2, n4⟩, ⟨n4, .run 1, n5⟩],
      n1, .deliver 1, n2, n2, .run 2, n3, .second, .frame 1, rfl, ?_, ?_, ?_⟩
    all_goals decide

theorem nested_effect_only_cardinality :
    SignalCardinalityRace (execution effectOnce) (cardinality effectOnce) n0 :=
  limited_repetition_implies_cardinality (Or.inr rfl) nested_effect_repeats

theorem nested_effect_async_unsafe_and_race :
    SignalHandlerAsyncUnsafe (codeView effectOnce) .first ∧
    SignalHandlerRace (execution effectOnce) (timing effectOnce) (control effectOnce) (cardinality effectOnce) n0 := by
  have unsafeBody : SignalHandlerAsyncUnsafe (codeView effectOnce) .first :=
    ⟨trivial, trivial, .onceEffect .primary, List.Mem.head _,
      Or.inr ⟨Or.inr rfl, nested_effect_repeats⟩⟩
  refine ⟨unsafeBody, repetition_only_async_unsafe_implies_race ?_ unsafeBody⟩
  intro op member
  change op ∈ [Operation.onceEffect .primary, .returnToCaller] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [SignalHandlerCode.AsyncUnsafe, codeView]

theorem nested_effect_error_preserves_both_effects :
    effectOnce.firstEntry = .unrestricted ∧ n5.primary = 2 ∧
    effectCount n5 90 .first .primary = 2 ∧ n5.failure = some .effectLimitExceeded := ⟨rfl, rfl, rfl, rfl⟩

theorem cardinality_subjects_are_distinct :
    (cardinality entryOnce).requiresAtMostOnce .first 90 .handlerEntry ∧
    ¬ (cardinality entryOnce).requiresAtMostOnce .first 90 (.effect .primary) ∧
    ¬ (cardinality effectOnce).requiresAtMostOnce .first 90 .handlerEntry ∧
    (cardinality effectOnce).requiresAtMostOnce .first 90 (.effect .primary) := by decide

theorem timing_establishes_364 :
    SignalHandlerRace (execution reference) (timing reference) (control reference) (cardinality reference) (initial reference) :=
  Or.inl regular_interrupted_observation

theorem nonlocal_establishes_364 :
    SignalHandlerRace (execution escaping) (timing escaping) (control escaping) (cardinality escaping) (initial escaping) :=
  Or.inr (Or.inl actual_nonlocal_transfer_violates_return)

theorem sequential_once_establishes_364 :
    SignalHandlerRace (execution entryOnce) (timing entryOnce) (control entryOnce) (cardinality entryOnce) e0 :=
  Or.inr (Or.inr sequential_single_signal_entry_once)

abbrev guardedEntry : Config := { entryOnce with
  firstEntry := .guardOnce }

theorem guard_rejects_before_second_entry :
    (perform guardedEntry [.deliver 0, .run 1, .run 1, .deliver 0] (initial guardedEntry)).error = none ∧
    entryCount (execute guardedEntry [.deliver 0, .run 1, .run 1, .deliver 0] (initial guardedEntry)) 90 .first = 1 ∧
    (execute guardedEntry [.deliver 0, .run 1, .run 1, .deliver 0] (initial guardedEntry)).frames.head?.map Frame.activation = some 0 :=
  ⟨rfl, rfl, rfl⟩

abbrev guardedObservation : Config := { reference with
  firstCode := [.guardedObserve .primary, .returnToCaller] }
abbrev guardedActive : Machine := execute guardedObservation [.run 0, .deliver 0] (initial guardedObservation)
abbrev guardedResult : Machine := step guardedObservation guardedActive (.run 1)

theorem guard_rejects_before_observation :
    guardedResult.failure = none ∧ guardedResult.observations = [] ∧
    guardedResult.actions = guardedActive.actions ∧
    ¬ (timing guardedObservation).access guardedActive (.run 1) guardedResult .first 1 .primary := by
  exact ⟨rfl, rfl, rfl, by decide⟩

abbrev masked : Config := { reference with
  regularCode := [.mask, .beginShared .primary] }
abbrev maskedBefore : Machine := execute masked [.run 0, .run 0] (initial masked)

theorem masking_blocks_delivery_without_entry :
    (step masked maskedBefore (.deliver 0)).entries = [] ∧
    (step masked maskedBefore (.deliver 0)).failure = none ∧
    (step masked maskedBefore (.deliver 0)).trace = maskedBefore.trace ++ [(2, .deliver 0, .blocked)] ∧
    ¬ (execution masked).delivers maskedBefore (.deliver 0) (step masked maskedBefore (.deliver 0)) .first .first 1 (.frame 0) :=
  ⟨rfl, rfl, rfl, by decide⟩

abbrev atomicCode : Config := { reference with
  firstCode := [.atomic .primary, .returnToCaller] }
abbrev atomicActive : Machine := execute atomicCode [.run 0, .deliver 0] (initial atomicCode)

theorem atomic_access_is_real_and_permitted :
    (step atomicCode atomicActive (.run 1)).primary = 2 ∧
    (timing atomicCode).access atomicActive (.run 1) (step atomicCode atomicActive (.run 1)) .first 1 .primary ∧
    (timing atomicCode).permitted atomicActive (.run 1) (.frame 0) .primary .stableResource :=
  ⟨rfl, by decide, by decide⟩

abbrev otherResource : Config := { reference with
  firstCode := [.observe .secondary, .returnToCaller] }
abbrev otherActive : Machine := execute otherResource [.run 0, .deliver 0] (initial otherResource)

theorem unrelated_resource_cannot_borrow_window :
    (step otherResource otherActive (.run 1)).observations = [⟨1, .secondary, 0⟩] ∧
    (step otherResource otherActive (.run 1)).failure = none ∧
    ¬ (timing otherResource).sensitiveWork otherActive (.frame 0) .secondary .stableResource :=
  ⟨rfl, rfl, by decide⟩

theorem unrelated_handler_cannot_borrow_action :
    ¬ (timing reference).access regularEntered (.run 1) (step reference regularEntered (.run 1)) .second 1 .primary ∧
    ¬ (execution reference).suspended regularEntered 1 (.frame 99) := by decide

abbrev idempotent : Config := { reference with
  regularCode := []
  firstCode := [.setFlag .primary, .returnToCaller] }

theorem repeated_idempotent_effect_has_no_once_requirement :
    (execute idempotent [.deliver 0, .run 1, .run 1, .deliver 0, .run 2, .run 2] (initial idempotent)).primaryFlag = true ∧
    (execute idempotent [.deliver 0, .run 1, .run 1, .deliver 0, .run 2, .run 2] (initial idempotent)).failure = none ∧
    ¬ SignalCardinalityRace (execution idempotent) (cardinality idempotent) (initial idempotent) := by
  refine ⟨rfl, rfl, ?_⟩
  apply unrestricted_cardinality_excluded
  all_goals intro handler; cases handler <;> rfl

abbrev pureSignals : Config := { reference with
  firstSignal := some .first
  secondSignal := some .first
  firstCode := [.localAction, .returnToCaller]
  secondCode := [.localAction, .returnToCaller]
  regularCode := []
  returnPolicy := .mayEscape }

theorem safe_multiple_signal_association :
    MultipleSignalsSameHandler (codeView pureSignals) .first ∧
    ¬ SignalHandlerRace (execution pureSignals) (timing pureSignals) (control pureSignals) (cardinality pureSignals) (initial pureSignals) := by
  refine ⟨⟨trivial, trivial, .first, .second, by decide, rfl, rfl⟩, ?_⟩
  apply local_program_all_schedules_safe
  · intro operation member; cases member
  · intro handler operation member
    cases handler <;> simp_all [Config.code, pureSignals, LocalCode]
  · rfl
  · intro handler; cases handler <;> rfl
  · intro handler; cases handler <;> rfl

abbrev staticOnly : Config := { reference with
  firstSignal := none
  secondSignal := none
  firstCode := [.beginShared .primary, .returnToCaller] }

theorem nonreentrant_static_call_does_not_prove_dynamic_race :
    SignalHandlerNonReentrantCall (codeView staticOnly) .first ∧
    ¬ SignalHandlerRace (execution staticOnly) (timing staticOnly) (control staticOnly) (cardinality staticOnly) (initial staticOnly) := by
  refine ⟨⟨trivial, trivial, .beginShared .primary, .metadataManager, ?_, ?_, rfl⟩, ?_⟩
  · exact List.Mem.head _
  · exact ⟨rfl, Or.inl rfl⟩
  · apply no_associations_excludes_race
    intro signal; cases signal <;> rfl

def metadataHandler (resource : Resource) : Config :=
  { reference with firstCode := [.beginShared resource, .returnToCaller] }

theorem metadata_reentry_at_suspended_operation (resource : Resource) :
    let config := metadataHandler resource
    let entered := execute config [.run 0, .deliver 0] (initial config)
    let after := step config entered (.run 1)
    SignalHandlerNonReentrantCall (codeView config) .first ∧
    (execution config).executing entered .first 1 ∧ (execution config).suspended entered 1 (.frame 0) ∧
    (timing config).sensitiveWork entered (.frame 0) .primary .stableResource ∧
    after.read resource = entered.read resource + 1 ∧
    match resource with
    | .primary => after.failure = some .nonReentrantEntry
    | .secondary => after.failure = none ∧ after.primary = entered.primary := by
  refine ⟨⟨trivial, trivial, .beginShared resource, .metadataManager, List.Mem.head _, ⟨rfl, ?_⟩, rfl⟩, ?_⟩
  · cases resource <;> simp
  · cases resource <;> decide

abbrev staticInline : Config := { staticOnly with
  firstCode := [.observe .primary] }

theorem async_unsafe_static_code_does_not_prove_dynamic_race :
    SignalHandlerAsyncUnsafe (codeView staticInline) .first ∧
    ¬ SignalHandlerRace (execution staticInline) (timing staticInline) (control staticInline) (cardinality staticInline) (initial staticInline) := by
  refine ⟨⟨trivial, trivial, .observe .primary, List.Mem.head _, Or.inl (Or.inr (Or.inl trivial))⟩, ?_⟩
  apply no_associations_excludes_race
  intro signal; cases signal <;> rfl

theorem foreign_epoch_does_not_consume_current_budget :
    entryCount { e0 with
      entries := [⟨99, .first, .first, .frame 0, 89⟩] } 90 .first = 0 ∧
    effectCount { n0 with
      actions := [⟨99, .handler .first .first, .onceEffect .primary, 89⟩] } 90 .first .primary = 0 :=
  ⟨rfl, rfl⟩

theorem unknown_signal_retains_error_and_suffix :
    (perform reference [.deliver 9, .run 0] (initial reference)).error = some .unknownSignal ∧
    (perform reference [.deliver 9, .run 0] (initial reference)).remaining = [.run 0] ∧
    (perform reference [.deliver 9, .run 0] (initial reference)).state.entries = [] ∧
    (perform reference [.deliver 9, .run 0] (initial reference)).state.trace = [(0, .deliver 9, .error .unknownSignal)] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem wrong_activation_does_not_execute_code :
    (perform reference [.run 99, .run 0] (initial reference)).error = some .wrongActivation ∧
    (perform reference [.run 99, .run 0] (initial reference)).state.actions = [] ∧
    (perform reference [.run 99, .run 0] (initial reference)).remaining = [.run 0] := ⟨rfl, rfl, rfl⟩

theorem late_failure_retains_actual_effect_and_history :
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).error = some .unsupportedPrimitive ∧
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state.primary = 1 ∧
    effectCount (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state 90 .first .primary = 1 ∧
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state.trace.length = 3 ∧
    (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).remaining = [.run 1] := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem all_prior_trace_preserved (config state event) :
    ∃ suffix, (step config state event).trace = state.trace ++ suffix := step_preserves_history config state event

theorem every_halted_step_retains_actual_state (config state event reason) (halted : state.failure = some reason) :
    step config state event = state := halted_step_preserves_actual_state config state event reason halted

abbrev incompatibleHistory : List (TransitionSystem.History.Move Machine Event) :=
  [⟨n0, .deliver 0, n1⟩, ⟨n0, .deliver 1, step effectOnce n0 (.deliver 1)⟩]

theorem independent_paths_do_not_form_one_history (final : Machine) :
    ¬ TransitionSystem.History.Valid (Step effectOnce) n0 incompatibleHistory final := by
  intro valid
  cases valid with
  | cons _ tail => cases tail

theorem observation_without_signal_does_not_exclude_capability :
    (execute reference [.run 0, .run 0] (initial reference)).entries = [] ∧
    (execute reference [.run 0, .run 0] (initial reference)).working = [] ∧
    SignalHandlerRace (execution reference) (timing reference) (control reference) (cardinality reference) (initial reference) :=
  ⟨rfl, rfl, timing_establishes_364⟩

abbrev rejectedJump : Config := { escaping with
  firstCode := [.jump (.frame 99)] }
abbrev rejectedJumpBefore : Machine := step rejectedJump (initial rejectedJump) (.deliver 0)

theorem refused_jump_is_not_actual_transfer :
    (step rejectedJump rejectedJumpBefore (.run 1)).failure = some .unknownContinuation ∧
    (step rejectedJump rejectedJumpBefore (.run 1)).transfers = [] ∧
    (step rejectedJump rejectedJumpBefore (.run 1)).actions = [] ∧
    ¬ (control rejectedJump).transfers rejectedJumpBefore (.run 1) (step rejectedJump rejectedJumpBefore (.run 1)) .first 1 (.frame 99) :=
  ⟨rfl, rfl, rfl, by decide⟩

theorem unregistered_signal_is_audited :
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).error = some .unregisteredSignal ∧
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).state.entries = [] ∧
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).state.trace = [(0, .deliver 0, .error .unregisteredSignal)] ∧
    (perform staticOnly [.deliver 0, .run 0] (initial staticOnly)).remaining = [.run 0] := ⟨rfl, rfl, rfl, rfl⟩

end CWE.SignalRaceExamples
