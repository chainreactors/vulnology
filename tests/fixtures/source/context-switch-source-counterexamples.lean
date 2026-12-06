namespace SourceContextSwitchCounterexamples
open CWE CWE.ContextSwitchRuntime SourceContextSwitch SourceContextSwitchExamples
theorem exposedInsteadOfBound_has_complete_counterexample :
(SourceContextSwitchMutants.exposedInsteadOfBound.perform late) = (⟨.exposed,late,CWE.ContextSwitchRuntime.perform (.exposed) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.exposedInsteadOfBound.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.exposedInsteadOfBound.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.exposedInsteadOfBound.perform late).evaluation.state.proposals.getLast?.map Proposal.authority = some .untrusted ∧ (SourceContextSwitch.bound.perform late).evaluation.state.proposals.getLast?.map Proposal.authority = some .trusted) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem atomicInsteadOfBound_has_complete_counterexample :
(SourceContextSwitchMutants.atomicInsteadOfBound.perform ordinary) = (⟨.atomic,ordinary,CWE.ContextSwitchRuntime.perform (.atomic) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform ordinary = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.atomicInsteadOfBound.perform ordinary) ≠ SourceContextSwitch.bound.perform ordinary ∧
(SourceContextSwitchMutants.atomicInsteadOfBound.perform ordinary).evaluation ≠ (SourceContextSwitch.bound.perform ordinary).evaluation ∧
((SourceContextSwitchMutants.atomicInsteadOfBound.perform ordinary).evaluation.error = some .noSwitch ∧ (SourceContextSwitch.bound.perform ordinary).evaluation.error = none) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem rewriteTarget_has_complete_counterexample :
(SourceContextSwitchMutants.rewriteTarget.perform ordinary) = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events.map (fun event => match event with | .beginSwitch occurrence target => .beginSwitch occurrence (SourceContextSwitchMutants.otherContext target) | .request occurrence context => .request occurrence (SourceContextSwitchMutants.otherContext context) | .finishSwitch occurrence => .finishSwitch occurrence | .unsupported opcode => .unsupported opcode)) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform ordinary = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.rewriteTarget.perform ordinary) ≠ SourceContextSwitch.bound.perform ordinary ∧
(SourceContextSwitchMutants.rewriteTarget.perform ordinary).evaluation ≠ (SourceContextSwitch.bound.perform ordinary).evaluation ∧
((SourceContextSwitchMutants.rewriteTarget.perform ordinary).evaluation.state.presented = .peer ∧ (SourceContextSwitch.bound.perform ordinary).evaluation.state.presented = .trusted) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem rewriteOccurrence_has_complete_counterexample :
(SourceContextSwitchMutants.rewriteOccurrence.perform ordinary) = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events.map (fun event => match event with | .request occurrence context => .request (occurrence + 1) context | .beginSwitch occurrence target => .beginSwitch occurrence target | .finishSwitch occurrence => .finishSwitch occurrence | .unsupported opcode => .unsupported opcode)) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform ordinary = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.rewriteOccurrence.perform ordinary) ≠ SourceContextSwitch.bound.perform ordinary ∧
(SourceContextSwitchMutants.rewriteOccurrence.perform ordinary).evaluation ≠ (SourceContextSwitch.bound.perform ordinary).evaluation ∧
((SourceContextSwitchMutants.rewriteOccurrence.perform ordinary).evaluation.error = some .occurrenceMismatch ∧ (SourceContextSwitch.bound.perform ordinary).evaluation.error = none) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem dropError_has_complete_counterexample :
(SourceContextSwitchMutants.dropError.perform late) = (⟨.bound,late,{ CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial) with error := none }⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.dropError.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.dropError.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.dropError.perform late).evaluation.error = none ∧ (SourceContextSwitchMutants.dropError.perform late).evaluation.state.failure = some .unsupportedPrimitive) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem dropFailure_has_complete_counterexample :
(SourceContextSwitchMutants.dropFailure.perform late) = (⟨.bound,late,{ CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial) with state := { (CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)).state with failure := none } }⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.dropFailure.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.dropFailure.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.dropFailure.perform late).evaluation.error = some .unsupportedPrimitive ∧ (SourceContextSwitchMutants.dropFailure.perform late).evaluation.state.failure = none) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem dropProposals_has_complete_counterexample :
(SourceContextSwitchMutants.dropProposals.perform late) = (⟨.bound,late,{ CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial) with state := { (CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)).state with proposals := [] } }⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.dropProposals.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.dropProposals.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.dropProposals.perform late).evaluation.state.proposals = [] ∧ (SourceContextSwitch.bound.perform late).evaluation.state.proposals.length = 2) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem eraseTrace_has_complete_counterexample :
(SourceContextSwitchMutants.eraseTrace.perform late) = (⟨.bound,late,{ CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial) with state := { (CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)).state with trace := [] } }⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.eraseTrace.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.eraseTrace.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.eraseTrace.perform late).evaluation.state.trace = [] ∧ (SourceContextSwitch.bound.perform late).evaluation.state.trace.length = 6) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem eraseInitialTrace_has_complete_counterexample :
(SourceContextSwitchMutants.eraseInitialTrace.perform late) = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) ({ late.initial with trace := [] })⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.eraseInitialTrace.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.eraseInitialTrace.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.eraseInitialTrace.perform late).evaluation.state.trace.length = 3 ∧ (SourceContextSwitch.bound.perform late).evaluation.state.trace.length = 6) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem eraseRemaining_has_complete_counterexample :
(SourceContextSwitchMutants.eraseRemaining.perform late) = (⟨.bound,late,{ CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial) with remaining := [] }⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.eraseRemaining.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.eraseRemaining.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.eraseRemaining.perform late).evaluation.remaining = [] ∧ (SourceContextSwitch.bound.perform late).evaluation.remaining = [.finishSwitch 80]) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem continueAfterFailure_has_complete_counterexample :
(SourceContextSwitchMutants.continueAfterFailure.perform late) = (⟨.bound,late,⟨CWE.RaceExecution.execute (CWE.ContextSwitchRuntime.activeStep .bound) late.events late.initial,none,[]⟩⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.continueAfterFailure.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.continueAfterFailure.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.continueAfterFailure.perform late).evaluation.state.pending = none ∧ (SourceContextSwitchMutants.continueAfterFailure.perform late).evaluation.state.authority = .trusted ∧ (SourceContextSwitch.bound.perform late).evaluation.state.pending = some ⟨80,.untrusted,.trusted⟩) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem unknownPrimitiveAsNoop_has_complete_counterexample :
(SourceContextSwitchMutants.unknownPrimitiveAsNoop.perform unknown) = (⟨.bound,unknown,CWE.ContextSwitchRuntime.perform (.bound) (unknown.events.filter (fun event => match event with | .beginSwitch _ _ | .finishSwitch _ | .request _ _ => true | .unsupported _ => false)) (unknown.initial)⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform unknown = (⟨.bound,unknown,CWE.ContextSwitchRuntime.perform (.bound) (unknown.events) (unknown.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.unknownPrimitiveAsNoop.perform unknown) ≠ SourceContextSwitch.bound.perform unknown ∧
(SourceContextSwitchMutants.unknownPrimitiveAsNoop.perform unknown).evaluation ≠ (SourceContextSwitch.bound.perform unknown).evaluation ∧
((SourceContextSwitchMutants.unknownPrimitiveAsNoop.perform unknown).evaluation.error = none ∧ (SourceContextSwitch.bound.perform unknown).evaluation.error = some .unsupportedPrimitive) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem inventPending_has_complete_counterexample :
(SourceContextSwitchMutants.inventPending.perform missing) = (⟨.bound,missing,CWE.ContextSwitchRuntime.perform (.bound) (missing.events) ({ missing.initial with pending := some ⟨80,missing.initial.authority,missing.initial.presented⟩ })⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform missing = (⟨.bound,missing,CWE.ContextSwitchRuntime.perform (.bound) (missing.events) (missing.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.inventPending.perform missing) ≠ SourceContextSwitch.bound.perform missing ∧
(SourceContextSwitchMutants.inventPending.perform missing).evaluation ≠ (SourceContextSwitch.bound.perform missing).evaluation ∧
((SourceContextSwitchMutants.inventPending.perform missing).evaluation.error = none ∧ (SourceContextSwitch.bound.perform missing).evaluation.error = some .noSwitch) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem resetClock_has_complete_counterexample :
(SourceContextSwitchMutants.resetClock.perform ordinary) = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) ({ ordinary.initial with clock := 0 })⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform ordinary = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.resetClock.perform ordinary) ≠ SourceContextSwitch.bound.perform ordinary ∧
(SourceContextSwitchMutants.resetClock.perform ordinary).evaluation ≠ (SourceContextSwitch.bound.perform ordinary).evaluation ∧
((SourceContextSwitchMutants.resetClock.perform ordinary).evaluation.state.clock = 3 ∧ (SourceContextSwitch.bound.perform ordinary).evaluation.state.clock = 6) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem alterSourceIdentity_has_complete_counterexample :
(SourceContextSwitchMutants.alterSourceIdentity.perform ordinary) = (⟨.bound,{ ordinary with initial := {ordinary.initial with clock := 0} },CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) ({ ordinary.initial with clock := 0 })⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform ordinary = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.alterSourceIdentity.perform ordinary) ≠ SourceContextSwitch.bound.perform ordinary ∧
(SourceContextSwitchMutants.alterSourceIdentity.perform ordinary).evaluation ≠ (SourceContextSwitch.bound.perform ordinary).evaluation ∧
((SourceContextSwitchMutants.alterSourceIdentity.perform ordinary).source.initial.clock = 0 ∧ (SourceContextSwitchMutants.alterSourceIdentity.perform ordinary).source ≠ ordinary ∧ (SourceContextSwitch.bound.perform ordinary).source.initial.clock = 3) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem clearPartialState_has_complete_counterexample :
(SourceContextSwitchMutants.clearPartialState.perform late) = (⟨.bound,late,{ CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial) with state := late.initial }⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform late = (⟨.bound,late,CWE.ContextSwitchRuntime.perform (.bound) (late.events) (late.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.clearPartialState.perform late) ≠ SourceContextSwitch.bound.perform late ∧
(SourceContextSwitchMutants.clearPartialState.perform late).evaluation ≠ (SourceContextSwitch.bound.perform late).evaluation ∧
((SourceContextSwitchMutants.clearPartialState.perform late).evaluation.state.proposals.length = 1 ∧ (SourceContextSwitch.bound.perform late).evaluation.state.proposals.length = 2) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem denyAll_has_complete_counterexample :
(SourceContextSwitchMutants.denyAll.perform ordinary) = (⟨.bound,ordinary,⟨CWE.ContextSwitchRuntime.record ordinary.initial ordinary.initial (.beginSwitch 80 .trusted) (.error .inaccessible),some .inaccessible,ordinary.events.tail⟩⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform ordinary = (⟨.bound,ordinary,CWE.ContextSwitchRuntime.perform (.bound) (ordinary.events) (ordinary.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.denyAll.perform ordinary) ≠ SourceContextSwitch.bound.perform ordinary ∧
(SourceContextSwitchMutants.denyAll.perform ordinary).evaluation ≠ (SourceContextSwitch.bound.perform ordinary).evaluation ∧
((SourceContextSwitchMutants.denyAll.perform ordinary).evaluation.state.begun = [60] ∧ (SourceContextSwitch.bound.perform ordinary).evaluation.state.begun = [60,80]) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

theorem eraseOccurrenceHistory_has_complete_counterexample :
(SourceContextSwitchMutants.eraseOccurrenceHistory.perform duplicate) = (⟨.bound,duplicate,CWE.ContextSwitchRuntime.perform (.bound) (duplicate.events) ({ duplicate.initial with begun := [] })⟩ : SourceContextSwitch.Observation) ∧
SourceContextSwitch.bound.perform duplicate = (⟨.bound,duplicate,CWE.ContextSwitchRuntime.perform (.bound) (duplicate.events) (duplicate.initial)⟩ : SourceContextSwitch.Observation) ∧
(SourceContextSwitchMutants.eraseOccurrenceHistory.perform duplicate) ≠ SourceContextSwitch.bound.perform duplicate ∧
(SourceContextSwitchMutants.eraseOccurrenceHistory.perform duplicate).evaluation ≠ (SourceContextSwitch.bound.perform duplicate).evaluation ∧
((SourceContextSwitchMutants.eraseOccurrenceHistory.perform duplicate).evaluation.error = none ∧ (SourceContextSwitch.bound.perform duplicate).evaluation.error = some .duplicateOccurrence) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide

/-! Identity-only rejection has equal actual Output. It is not a behavioral witness. -/
theorem label_only_has_unchanged_output :
(SourceContextSwitchMutants.labelOnly.perform ordinary).evaluation = (SourceContextSwitch.bound.perform ordinary).evaluation ∧
(SourceContextSwitchMutants.labelOnly.perform ordinary).program = .exposed ∧
(SourceContextSwitchMutants.labelOnly.perform ordinary).source = ordinary ∧
SourceContextSwitchMutants.labelOnly.program = .exposed ∧ SourceContextSwitchMutants.labelOnly.program ≠ SourceContextSwitch.bound.program := by decide
end SourceContextSwitchCounterexamples
