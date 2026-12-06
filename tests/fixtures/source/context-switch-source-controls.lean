/-! Four fixed programs in the original finite context-switch language. The
caller supplies complete initial state and original events, never a replacement
program. Source capture calls the original first-error runtime once. -/
namespace SourceContextSwitch

open CWE CWE.ContextSwitchRuntime

structure Input where
  events : List Event
  initial : Machine
  deriving DecidableEq
abbrev Output := CWE.RaceExecution.Output Machine Event Failure
structure Observation where
  program : Mode
  source : Input
  evaluation : Output
  deriving DecidableEq
structure Code where
  program : Mode
  step : Machine → Event → Machine
  perform : Input → Observation

def capture (program : Mode) (input : Input) (actual : Output) : Observation := ⟨program,input,actual⟩

/-- Construction fixes the actual source program. It is not an input selector. -/
def reference (program : Mode) : Code where
  program := program
  step := CWE.ContextSwitchRuntime.step program
  perform := fun input => capture program input
    (CWE.ContextSwitchRuntime.perform program input.events input.initial)

def exposed : Code := reference .exposed
def bound : Code := reference .bound
def atomic : Code := reference .atomic
def inaccessible : Code := reference .inaccessible

def interpretation (code : Code) : SecurityContextSwitch Machine Event Nat CWE.ContextSwitchRuntime.Context :=
  {CWE.ContextSwitchRuntime.interpretation code.program with step := CWE.RaceExecution.Step code.step}

def ExpectedBehavior (code : Code) : Mode → Prop
  | .exposed => ContextSwitchRace (interpretation code) (initial .trusted) ∧
      ContextSwitchRace (interpretation code) (initial .untrusted)
  | .bound | .atomic | .inaccessible => ∀ state, ¬ ContextSwitchRace (interpretation code) state

/-- Every clause stays identical for canonical and strict mutation goals. The
expected fixed program never follows a mutant's replacement label or behavior. -/
def CompleteContract (code : Code) (expected : Mode) : Prop :=
  code.program = expected ∧
  (∀ state event, code.step state event = CWE.ContextSwitchRuntime.step expected state event) ∧
  (∀ input, code.perform input = ⟨expected,input,CWE.ContextSwitchRuntime.perform expected input.events input.initial⟩) ∧
  (∀ input, (code.perform input).program = expected ∧ (code.perform input).source = input ∧
    (code.perform input).evaluation = CWE.ContextSwitchRuntime.perform expected input.events input.initial) ∧
  (∀ state, ContextSwitchRace (interpretation code) state ↔
    ContextSwitchRace (CWE.ContextSwitchRuntime.interpretation expected) state) ∧
  ExpectedBehavior code expected

theorem same_interpretation (code : Code) (expected : Mode)
    (program : code.program = expected)
    (operation : ∀ state event, code.step state event = CWE.ContextSwitchRuntime.step expected state event) :
    interpretation code = CWE.ContextSwitchRuntime.interpretation expected := by
  have sameOperation : code.step = CWE.ContextSwitchRuntime.step expected :=
    funext (fun state => funext (fun event => operation state event))
  unfold interpretation
  rw [program,sameOperation]

theorem complete_contract (code : Code) (expected : Mode)
    (program : code.program = expected)
    (operation : ∀ state event, code.step state event = CWE.ContextSwitchRuntime.step expected state event)
    (preservation : ∀ input, code.perform input =
      ⟨expected,input,CWE.ContextSwitchRuntime.perform expected input.events input.initial⟩) :
    CompleteContract code expected := by
  have same := same_interpretation code expected program operation
  refine ⟨program,operation,preservation,?_,?_,?_⟩
  · intro input
    rw [preservation input]
    exact ⟨rfl,rfl,rfl⟩
  · intro state
    rw [same]
  · cases expected with
    | exposed =>
      simpa only [ExpectedBehavior,same] using
        And.intro CWE.ContextSwitchExamples.trusted_to_untrusted_window CWE.ContextSwitchExamples.untrusted_to_trusted_window
    | bound => simpa only [ExpectedBehavior,same] using CWE.ContextSwitchRuntime.bound_all_schedules_safe
    | atomic => simpa only [ExpectedBehavior,same] using CWE.ContextSwitchRuntime.atomic_all_schedules_safe
    | inaccessible => simpa only [ExpectedBehavior,same] using CWE.ContextSwitchRuntime.inaccessible_all_schedules_safe

end SourceContextSwitch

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

/-! Deliberate source-preservation controls. Safe atomic/inaccessible programs
remain valid in their own right; replacing a fixed bound program is a different
execution. No mutation here is a production fallback. -/
namespace SourceContextSwitchMutants

open CWE CWE.ContextSwitchRuntime SourceContextSwitch

def alterOutput (change : Input → Output → Output) : Code :=
  {bound with
    perform := fun input =>
      let actual := bound.perform input
      {actual with evaluation := change input actual.evaluation}}

def runChanged (change : Input → Input) : Code :=
  {bound with
    perform := fun input =>
      let changed := change input
      capture .bound input (CWE.ContextSwitchRuntime.perform .bound changed.events changed.initial)}

def exposedInsteadOfBound : Code := exposed
def atomicInsteadOfBound : Code := atomic

def otherContext : CWE.ContextSwitchRuntime.Context → CWE.ContextSwitchRuntime.Context
  | .trusted => .peer | .untrusted => .untrusted | .peer => .peer
def rewriteTarget : Code := runChanged fun input =>
  {input with events := input.events.map (fun event => match event with
    | .beginSwitch occurrence target => .beginSwitch occurrence (otherContext target)
    | .request occurrence context => .request occurrence (otherContext context)
    | .finishSwitch occurrence => .finishSwitch occurrence
    | .unsupported opcode => .unsupported opcode)}

def rewriteOccurrence : Code := runChanged fun input =>
  {input with events := input.events.map (fun event => match event with
    | .request occurrence context => .request (occurrence + 1) context
    | .beginSwitch occurrence target => .beginSwitch occurrence target
    | .finishSwitch occurrence => .finishSwitch occurrence
    | .unsupported opcode => .unsupported opcode)}

def dropError : Code := alterOutput fun _ actual => {actual with error := none}
def dropFailure : Code := alterOutput fun _ actual => {actual with state := {actual.state with failure := none}}
def dropProposals : Code := alterOutput fun _ actual => {actual with state := {actual.state with proposals := []}}
def eraseTrace : Code := alterOutput fun _ actual => {actual with state := {actual.state with trace := []}}
def eraseInitialTrace : Code := runChanged fun input => {input with initial := {input.initial with trace := []}}
def eraseRemaining : Code := alterOutput fun _ actual => {actual with remaining := []}

def continueAfterFailure : Code :=
  {bound with
    perform := fun input =>
      capture .bound input
        ⟨CWE.RaceExecution.execute (CWE.ContextSwitchRuntime.activeStep .bound) input.events input.initial,none,[]⟩}

def unknownPrimitiveAsNoop : Code := runChanged fun input =>
  {input with events := input.events.filter (fun event => match event with
    | .beginSwitch _ _ | .finishSwitch _ | .request _ _ => true
    | .unsupported _ => false)}

def inventPending : Code := runChanged fun input =>
  {input with initial := {input.initial with pending := some ⟨80,input.initial.authority,input.initial.presented⟩}}
def resetClock : Code := runChanged fun input => {input with initial := {input.initial with clock := 0}}

def alterSourceIdentity : Code :=
  {bound with
    perform := fun input =>
      let changed := {input with initial := {input.initial with clock := 0}}
      capture .bound changed (CWE.ContextSwitchRuntime.perform .bound changed.events changed.initial)}

def clearPartialState : Code := alterOutput fun input actual =>
  match actual.error with | none => actual | some _ => {actual with state := input.initial}

def deniedStep (state : Machine) (event : Event) : Machine :=
  record state state event (.error .inaccessible)
def denyAll : Code where
  program := .bound
  step := deniedStep
  perform := fun input => capture .bound input
    (CWE.RaceExecution.perform deniedStep Machine.failure input.events input.initial)

def eraseOccurrenceHistory : Code := runChanged fun input => {input with initial := {input.initial with begun := []}}

/-- Output is exactly unchanged. This is solely an identity-contract rejection,
never counted as an accepted actual-execution counterexample. -/
def labelOnly : Code :=
  {bound with
    program := .exposed
    perform := fun input =>
      let actual := bound.perform input
      {actual with program := .exposed}}

end SourceContextSwitchMutants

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
