namespace SourceContextSwitchExamples

open CWE CWE.ContextSwitchRuntime SourceContextSwitch

/-- A real completed earlier call supplies existing effects, identity history,
clock and trace; it is not a fabricated empty-safe initial state. -/
abbrev prior : Machine := CWE.ContextSwitchRuntime.execute .bound
  [.beginSwitch 60 .untrusted,.request 60 .untrusted,.finishSwitch 60] (initial .trusted)
abbrev ordinary : Input := ⟨[.beginSwitch 80 .trusted,.request 80 .trusted,.finishSwitch 80],prior⟩
abbrev late : Input := ⟨[.beginSwitch 80 .trusted,.request 80 .trusted,.unsupported 9,.finishSwitch 80],prior⟩
abbrev wrongOccurrence : Input := ⟨[.beginSwitch 80 .trusted,.request 81 .trusted,.finishSwitch 80],prior⟩
abbrev wrongContext : Input := ⟨[.beginSwitch 80 .trusted,.request 80 .untrusted,.finishSwitch 80],prior⟩
abbrev missing : Input := ⟨[.request 80 .untrusted,.finishSwitch 80],prior⟩
abbrev duplicate : Input := ⟨[.beginSwitch 60 .trusted,.finishSwitch 60],prior⟩
abbrev alreadyPending : Input := ⟨[.beginSwitch 80 .trusted,.beginSwitch 81 .peer,.finishSwitch 80],prior⟩
abbrev unknown : Input := ⟨[.unsupported 9,.beginSwitch 80 .trusted],prior⟩
abbrev failed : Input := ⟨[.finishSwitch 80,.beginSwitch 81 .peer],(bound.perform late).evaluation.state⟩

theorem bound_keeps_real_prior_and_correct_authority :
    (bound.perform ordinary).program = .bound ∧ (bound.perform ordinary).source = ordinary ∧
    (bound.perform ordinary).evaluation.error = none ∧
    (bound.perform ordinary).evaluation.state.pending = none ∧
    (bound.perform ordinary).evaluation.state.proposals = [⟨60,.untrusted,.untrusted⟩,⟨80,.trusted,.trusted⟩] ∧
    (bound.perform ordinary).evaluation.state.begun = [60,80] ∧
    (bound.perform ordinary).evaluation.state.clock = 6 ∧
    (bound.perform ordinary).evaluation.state.trace.length = 6 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem late_error_retains_entire_partial_state :
    (bound.perform late).evaluation =
      ⟨CWE.ContextSwitchRuntime.execute .bound (late.events.take 3) prior,some .unsupportedPrimitive,[.finishSwitch 80]⟩ ∧
    (bound.perform late).evaluation.state.pending = some ⟨80,.untrusted,.trusted⟩ ∧
    (bound.perform late).evaluation.state.proposals = [⟨60,.untrusted,.untrusted⟩,⟨80,.trusted,.trusted⟩] ∧
    (bound.perform late).evaluation.state.trace.length = 6 := ⟨rfl,rfl,rfl,rfl⟩

theorem wrong_identity_is_not_a_successful_reference_call :
    (bound.perform wrongOccurrence).evaluation.error = some .occurrenceMismatch ∧
    (bound.perform wrongContext).evaluation.error = some .contextMismatch ∧
    (bound.perform missing).evaluation.error = some .noSwitch ∧
    (bound.perform duplicate).evaluation.error = some .duplicateOccurrence ∧
    (bound.perform alreadyPending).evaluation.error = some .alreadySwitching := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem inaccessible_rejects_without_finishing :
    (inaccessible.perform ordinary).evaluation.error = some .inaccessible ∧
    (inaccessible.perform ordinary).evaluation.state.pending = some ⟨80,.untrusted,.trusted⟩ ∧
    (inaccessible.perform ordinary).evaluation.state.proposals = prior.proposals ∧
    (inaccessible.perform ordinary).evaluation.remaining = [.finishSwitch 80] := ⟨rfl,rfl,rfl,rfl⟩

theorem atomic_has_already_switched_before_request :
    (atomic.perform ordinary).evaluation.error = some .noSwitch ∧
    (atomic.perform ordinary).evaluation.state.presented = .trusted ∧
    (atomic.perform ordinary).evaluation.state.authority = .trusted ∧
    (atomic.perform ordinary).evaluation.state.pending = none ∧
    (atomic.perform ordinary).evaluation.remaining = [.finishSwitch 80] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem first_error_retains_every_unexecuted_event :
    (bound.perform failed).evaluation = ⟨failed.initial,some .unsupportedPrimitive,failed.events⟩ := rfl

theorem same_class_is_not_a_boundary :
    securityClass .untrusted = securityClass .peer ∧
    ¬ (SourceContextSwitch.interpretation exposed).crossesBoundary .untrusted .peer := by
  refine ⟨rfl, ?_⟩
  change ¬ (securityClass .untrusted ≠ securityClass .peer)
  decide

end SourceContextSwitchExamples
