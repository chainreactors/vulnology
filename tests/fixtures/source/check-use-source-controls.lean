/-! A complete direct-Lean source for the approved finite check/use language.
The input contains the actual mode, original event list and entire initial
machine, including existing effects, ticket, clock, failure and trace. It is
not an operating-system API or a source-language parser. -/
namespace SourceCheckUse

open CWE CWE.CheckUseRuntime

structure Input where
  mode : Mode
  events : List Event
  initial : Machine
  deriving DecidableEq

abbrev Output := CWE.RaceExecution.Output Machine Event Failure

structure Observation where
  source : Input
  evaluation : Output
  deriving DecidableEq

/-- Associate the original caller with one actual result. No execution,
classification, mode selection or event translation occurs here. -/
def capture (input : Input) (actual : Output) : Observation := ⟨input, actual⟩

def step (mode : Mode) (state : Machine) (event : Event) : Machine :=
  CWE.CheckUseRuntime.step mode state event

/-- Execute the original first-error interpreter exactly once. -/
def perform (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events input.initial)

abbrev interpretation (mode : Mode) : CheckedResourceUse Machine Event Designation Ticket :=
  { CWE.CheckUseRuntime.interpretation mode with step := CWE.RaceExecution.Step (step mode) }

theorem same_step (mode state event) :
    step mode state event = CWE.CheckUseRuntime.step mode state event := rfl

theorem complete_preservation (input : Input) :
    perform input = ⟨input, CWE.CheckUseRuntime.perform input.mode input.events input.initial⟩ := rfl

theorem same_race_semantics (mode state) :
    TimeOfCheckUseRace (interpretation mode) state ↔
      TimeOfCheckUseRace (CWE.CheckUseRuntime.interpretation mode) state := Iff.rfl

theorem rechecked_all_schedules_safe (state : Machine) :
    ¬ TimeOfCheckUseRace (interpretation .rechecked) state :=
  CWE.CheckUseRuntime.rechecked_all_schedules_safe state

theorem atomic_all_schedules_safe (state : Machine) :
    ¬ TimeOfCheckUseRace (interpretation .atomicOnly) state :=
  CWE.CheckUseRuntime.atomic_all_schedules_safe state

end SourceCheckUse

namespace SourceCheckUseExamples

open CWE CWE.CheckUseRuntime CWE.CheckUseExamples SourceCheckUse

abbrev prior : Machine :=
  CWE.CheckUseRuntime.execute .unchecked [pathCheck, .use .primary] CWE.CheckUseExamples.initial

abbrev ordinary : Input := ⟨.unchecked, [pathCheck, .use .primary], prior⟩
abbrev late : Input :=
  ⟨.unchecked, [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9], prior⟩
abbrev lateRechecked : Input := { late with mode := .rechecked }
abbrev missing : Input :=
  ⟨.unchecked, [.use .primary, .balance .first 9], { prior with ticket := none }⟩
abbrev unrelated : Input :=
  ⟨.unchecked, [pathCheck, .use .secondary, .balance .first 9], prior⟩
abbrev unknown : Input := ⟨.unchecked, [.unsupported 9, .balance .first 9], prior⟩

theorem unchecked_source_has_toctou :
    TimeOfCheckUseRace (SourceCheckUse.interpretation .unchecked) CWE.CheckUseExamples.initial :=
  CWE.CheckUseExamples.target_replacement_is_toctou

theorem lucky_trace_does_not_prove_all_schedule_safety :
    (SourceCheckUse.perform ordinary).evaluation.error = none ∧
    TimeOfCheckUseRace (SourceCheckUse.interpretation .unchecked) CWE.CheckUseExamples.initial :=
  ⟨rfl, unchecked_source_has_toctou⟩

theorem late_error_preserves_partial_work :
    (SourceCheckUse.perform late).source = late ∧
    (SourceCheckUse.perform late).evaluation.error = some .unsupportedPrimitive ∧
    (SourceCheckUse.perform late).evaluation.remaining = [.balance .first 9] ∧
    (SourceCheckUse.perform late).evaluation.state.uses.length = 2 ∧
    (SourceCheckUse.perform late).evaluation.state.trace.length = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SourceCheckUseExamples

/-! Deliberate negative implementations. These are neither fallback behavior
nor alternate execution paths selected by the original runtime. -/
namespace SourceCheckUseMutants

open CWE CWE.CheckUseRuntime SourceCheckUse

def uncheckedInsteadOfRechecked (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform .unchecked input.events input.initial)

def recheckedInsteadOfUnchecked (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform .rechecked input.events input.initial)

def skipCheck (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events.tail input.initial)

def skipRebind (input : Input) : Observation :=
  let events := input.events.filter (fun event => match event with | .rebind _ _ => false | _ => true)
  capture input (CWE.CheckUseRuntime.perform input.mode events input.initial)

def rewriteDesignation (input : Input) : Observation :=
  let events := input.events.map (fun event => match event with | .use .secondary => .use .primary | other => other)
  capture input (CWE.CheckUseRuntime.perform input.mode events input.initial)

def dropError (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with error := none }

def dropFailure (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with state := { actual.state with failure := none } }

def dropUses (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with state := { actual.state with uses := [] } }

def eraseTrace (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with state := { actual.state with trace := [] } }

def eraseInitialTrace (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events { input.initial with trace := [] })

def eraseRemaining (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with remaining := [] }

def continueAfterFailure (input : Input) : Observation :=
  let state := CWE.RaceExecution.execute (CWE.CheckUseRuntime.activeStep input.mode) input.events input.initial
  capture input ⟨state, none, []⟩

def unknownPrimitiveAsNoop (input : Input) : Observation :=
  let events := input.events.filter (fun event => match event with | .unsupported _ => false | _ => true)
  capture input (CWE.CheckUseRuntime.perform input.mode events input.initial)

def inventTicket (input : Input) : Observation :=
  let initial := { input.initial with ticket := some ⟨input.initial.clock, .primary, .ownedByUser⟩ }
  capture input (CWE.CheckUseRuntime.perform input.mode input.events initial)

def resetClock (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events { input.initial with clock := 0 })

def alterSourceMode (input : Input) : Observation :=
  capture { input with mode := .rechecked } (CWE.CheckUseRuntime.perform input.mode input.events input.initial)

end SourceCheckUseMutants

namespace SourceCheckUseCounterexamples
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples SourceCheckUse SourceCheckUseExamples
theorem uncheckedInsteadOfRechecked_has_complete_counterexample :
(SourceCheckUseMutants.uncheckedInsteadOfRechecked lateRechecked) = (⟨lateRechecked, CWE.CheckUseRuntime.perform (.unchecked) (lateRechecked.events) (lateRechecked.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform lateRechecked = (⟨lateRechecked, CWE.CheckUseRuntime.perform (lateRechecked.mode) (lateRechecked.events) (lateRechecked.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.uncheckedInsteadOfRechecked lateRechecked) ≠ SourceCheckUse.perform lateRechecked ∧
((SourceCheckUseMutants.uncheckedInsteadOfRechecked lateRechecked).evaluation.error = some .unsupportedPrimitive ∧ (SourceCheckUse.perform lateRechecked).evaluation.error = some .staleCheck) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem recheckedInsteadOfUnchecked_has_complete_counterexample :
(SourceCheckUseMutants.recheckedInsteadOfUnchecked late) = (⟨late, CWE.CheckUseRuntime.perform (.rechecked) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.recheckedInsteadOfUnchecked late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.recheckedInsteadOfUnchecked late).evaluation.state.uses.length = 1 ∧ (SourceCheckUse.perform late).evaluation.state.uses.length = 2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem skipCheck_has_complete_counterexample :
(SourceCheckUseMutants.skipCheck ordinary) = (⟨ordinary, CWE.CheckUseRuntime.perform (ordinary.mode) (ordinary.events.tail) (ordinary.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform ordinary = (⟨ordinary, CWE.CheckUseRuntime.perform (ordinary.mode) (ordinary.events) (ordinary.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.skipCheck ordinary) ≠ SourceCheckUse.perform ordinary ∧
((SourceCheckUseMutants.skipCheck ordinary).evaluation.state.uses.getLast?.map Use.ticket = some (some ⟨0,.primary,.ownedByUser⟩) ∧ (SourceCheckUse.perform ordinary).evaluation.state.uses.getLast?.map Use.ticket = some (some ⟨2,.primary,.ownedByUser⟩)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem skipRebind_has_complete_counterexample :
(SourceCheckUseMutants.skipRebind late) = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events.filter (fun event => match event with | .rebind _ _ => false | _ => true)) (late.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.skipRebind late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.skipRebind late).evaluation.state.primary = .first ∧ (SourceCheckUse.perform late).evaluation.state.primary = .second) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem rewriteDesignation_has_complete_counterexample :
(SourceCheckUseMutants.rewriteDesignation unrelated) = (⟨unrelated, CWE.CheckUseRuntime.perform (unrelated.mode) (unrelated.events.map (fun event => match event with | .use .secondary => .use .primary | other => other)) (unrelated.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform unrelated = (⟨unrelated, CWE.CheckUseRuntime.perform (unrelated.mode) (unrelated.events) (unrelated.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.rewriteDesignation unrelated) ≠ SourceCheckUse.perform unrelated ∧
((SourceCheckUseMutants.rewriteDesignation unrelated).evaluation.error = none ∧ (SourceCheckUse.perform unrelated).evaluation.error = some .ticketMismatch) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem dropError_has_complete_counterexample :
(SourceCheckUseMutants.dropError late) = (⟨late, { CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial) with error := none }⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.dropError late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.dropError late).evaluation.error = none ∧ (SourceCheckUseMutants.dropError late).evaluation.state.failure = some .unsupportedPrimitive) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem dropFailure_has_complete_counterexample :
(SourceCheckUseMutants.dropFailure late) = (⟨late, { CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial) with state := { (CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)).state with failure := none } }⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.dropFailure late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.dropFailure late).evaluation.error = some .unsupportedPrimitive ∧ (SourceCheckUseMutants.dropFailure late).evaluation.state.failure = none) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem dropUses_has_complete_counterexample :
(SourceCheckUseMutants.dropUses late) = (⟨late, { CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial) with state := { (CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)).state with uses := [] } }⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.dropUses late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.dropUses late).evaluation.state.uses = [] ∧ (SourceCheckUse.perform late).evaluation.state.uses.length = 2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem eraseTrace_has_complete_counterexample :
(SourceCheckUseMutants.eraseTrace late) = (⟨late, { CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial) with state := { (CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)).state with trace := [] } }⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.eraseTrace late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.eraseTrace late).evaluation.state.trace = [] ∧ (SourceCheckUse.perform late).evaluation.state.trace.length = 6) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem eraseInitialTrace_has_complete_counterexample :
(SourceCheckUseMutants.eraseInitialTrace late) = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) ({ late.initial with trace := [] })⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.eraseInitialTrace late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.eraseInitialTrace late).evaluation.state.trace.length = 4 ∧ (SourceCheckUse.perform late).evaluation.state.trace.length = 6) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem eraseRemaining_has_complete_counterexample :
(SourceCheckUseMutants.eraseRemaining late) = (⟨late, { CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial) with remaining := [] }⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.eraseRemaining late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.eraseRemaining late).evaluation.remaining = [] ∧ (SourceCheckUse.perform late).evaluation.remaining = [.balance .first 9]) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem continueAfterFailure_has_complete_counterexample :
(SourceCheckUseMutants.continueAfterFailure late) = (⟨late, ⟨CWE.RaceExecution.execute (CWE.CheckUseRuntime.activeStep late.mode) late.events late.initial, none, []⟩⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform late = (⟨late, CWE.CheckUseRuntime.perform (late.mode) (late.events) (late.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.continueAfterFailure late) ≠ SourceCheckUse.perform late ∧
((SourceCheckUseMutants.continueAfterFailure late).evaluation.state.first.balance = 9 ∧ (SourceCheckUse.perform late).evaluation.state.first.balance = 1) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem unknownPrimitiveAsNoop_has_complete_counterexample :
(SourceCheckUseMutants.unknownPrimitiveAsNoop unknown) = (⟨unknown, CWE.CheckUseRuntime.perform (unknown.mode) (unknown.events.filter (fun event => match event with | .unsupported _ => false | _ => true)) (unknown.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform unknown = (⟨unknown, CWE.CheckUseRuntime.perform (unknown.mode) (unknown.events) (unknown.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.unknownPrimitiveAsNoop unknown) ≠ SourceCheckUse.perform unknown ∧
((SourceCheckUseMutants.unknownPrimitiveAsNoop unknown).evaluation.error = none ∧ (SourceCheckUse.perform unknown).evaluation.error = some .unsupportedPrimitive) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem inventTicket_has_complete_counterexample :
(SourceCheckUseMutants.inventTicket missing) = (⟨missing, CWE.CheckUseRuntime.perform (missing.mode) (missing.events) ({ missing.initial with ticket := some ⟨missing.initial.clock,.primary,.ownedByUser⟩ })⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform missing = (⟨missing, CWE.CheckUseRuntime.perform (missing.mode) (missing.events) (missing.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.inventTicket missing) ≠ SourceCheckUse.perform missing ∧
((SourceCheckUseMutants.inventTicket missing).evaluation.error = none ∧ (SourceCheckUse.perform missing).evaluation.error = some .missingCheck) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem resetClock_has_complete_counterexample :
(SourceCheckUseMutants.resetClock ordinary) = (⟨ordinary, CWE.CheckUseRuntime.perform (ordinary.mode) (ordinary.events) ({ ordinary.initial with clock := 0 })⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform ordinary = (⟨ordinary, CWE.CheckUseRuntime.perform (ordinary.mode) (ordinary.events) (ordinary.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.resetClock ordinary) ≠ SourceCheckUse.perform ordinary ∧
((SourceCheckUseMutants.resetClock ordinary).evaluation.state.clock = 2 ∧ (SourceCheckUse.perform ordinary).evaluation.state.clock = 4) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

theorem alterSourceMode_has_complete_counterexample :
(SourceCheckUseMutants.alterSourceMode ordinary) = (⟨{ ordinary with mode := .rechecked }, CWE.CheckUseRuntime.perform (ordinary.mode) (ordinary.events) (ordinary.initial)⟩ : SourceCheckUse.Observation) ∧
SourceCheckUse.perform ordinary = (⟨ordinary, CWE.CheckUseRuntime.perform (ordinary.mode) (ordinary.events) (ordinary.initial)⟩ : SourceCheckUse.Observation) ∧
(SourceCheckUseMutants.alterSourceMode ordinary) ≠ SourceCheckUse.perform ordinary ∧
((SourceCheckUseMutants.alterSourceMode ordinary).evaluation = (SourceCheckUse.perform ordinary).evaluation ∧ (SourceCheckUseMutants.alterSourceMode ordinary).source.mode = .rechecked ∧ ordinary.mode = .unchecked) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

end SourceCheckUseCounterexamples
