/-! Complete original fixed-program finite signal source. Program is a
source constant. Every original function requires an all-input refinement;
this declaration or one observed execution alone supplies none. -/
namespace SourceSignal

open CWE.SignalRaceRuntime CWE.SignalSourceBoundary

def program : Config := CWE.SignalRaceExamples.pureSignals

def step (state : Machine) (event : Event) : Machine :=
  CWE.SignalRaceRuntime.step program state event

def execute (events : List Event) (initialState : Machine) : Machine :=
  CWE.SignalRaceRuntime.execute program events initialState

def history (events : List Event) (initialState : Machine) : History :=
  CWE.SignalRaceRuntime.history program events initialState

def perform (events : List Event) (initialState : Machine) (prior : History) : RunResult :=
  CWE.SignalSourceBoundary.run program events initialState prior

end SourceSignal

/-! Capture one complete original source call. Fixed program identity and the
full caller remain attached to its exact result. No execution or classification
occurs in capture, and no runtime selector is inferred from a program label. -/
namespace SourceSignalBound

open CWE.SignalRaceRuntime CWE.SignalSourceBoundary

def step (state : Machine) (event : Event) : Bound StepCaller Machine :=
  let actual := SourceSignal.step state event
  ⟨SourceSignal.program, ⟨state, event⟩, actual⟩

def execute (events : List Event) (initialState : Machine) : Bound ScheduleCaller Machine :=
  let actual := SourceSignal.execute events initialState
  ⟨SourceSignal.program, ⟨events, initialState⟩, actual⟩

def history (events : List Event) (initialState : Machine) : Bound ScheduleCaller History :=
  let actual := SourceSignal.history events initialState
  ⟨SourceSignal.program, ⟨events, initialState⟩, actual⟩

def perform (events : List Event) (initialState : Machine) (prior : History) : Bound RunCaller RunResult :=
  let actual := SourceSignal.perform events initialState prior
  ⟨SourceSignal.program, ⟨events, initialState, prior⟩, actual⟩

end SourceSignalBound

/-! Complete finite callers. The nonempty supplied prior history deliberately
has no Valid premise and is never used to prove a dynamic race. Old trace,
entries, effects, observations, transfers and other scope identities survive. -/
namespace SourceSignalInputs

open CWE.SignalRaceRuntime CWE.SignalSourceBoundary

abbrev safeProgram : Config := CWE.SignalRaceExamples.pureSignals
abbrev timingProgram : Config := CWE.SignalRaceExamples.reference
abbrev reentryProgram : Config := CWE.SignalRaceExamples.reentrant
abbrev jumpProgram : Config := CWE.SignalRaceExamples.escaping
abbrev entryProgram : Config := CWE.SignalRaceExamples.entryOnce
abbrev effectProgram : Config := CWE.SignalRaceExamples.effectOnce
abbrev permittedJumpProgram : Config := CWE.SignalRaceExamples.permittedEscape
abbrev unregisteredProgram : Config := CWE.SignalRaceExamples.staticOnly

abbrev seed (config : Config) : Machine := { initial config with
  primary := 10
  secondary := 20
  primaryFlag := true
  atomics := 2
  locals := 5
  entries := [⟨77, .second, .second, .frame 88, 89⟩]
  actions := [⟨77, .handler .second .second, .setFlag .secondary, 89⟩]
  observations := [⟨77, .secondary, 20⟩]
  transfers := [⟨77, .frame 88⟩]
  clock := 40
  trace := [(39, .run 88, .finished)] }

abbrev priorHistory : History :=
  [⟨seed safeProgram, .deliver 77, seed timingProgram⟩]

abbrev lateInitial : Machine := { seed safeProgram with
  frames := [⟨0, .regular, [.atomic .primary, .localAction], none⟩] }
abbrev lateEvents : List Event := [.run 0, .deliver 0, .run 1, .unsupported 9, .run 1]
abbrev lateCaller : RunCaller := ⟨lateEvents, lateInitial, priorHistory⟩
abbrev timingCaller : RunCaller :=
  ⟨[.run 0, .deliver 0, .run 1, .unsupported 9, .run 1], seed timingProgram, priorHistory⟩
abbrev reentryCaller : RunCaller :=
  ⟨[.deliver 0, .run 1, .deliver 1, .run 2, .unsupported 9], seed reentryProgram, priorHistory⟩
abbrev jumpCaller : RunCaller :=
  ⟨[.deliver 0, .run 1, .unsupported 9], seed jumpProgram, priorHistory⟩
abbrev entryCaller : RunCaller :=
  ⟨[.deliver 0, .run 1, .run 1, .deliver 0, .run 2], seed entryProgram, priorHistory⟩
abbrev effectCaller : RunCaller :=
  ⟨[.deliver 0, .deliver 1, .run 2, .run 2, .run 1, .unsupported 9], seed effectProgram, priorHistory⟩
abbrev unknownCaller : RunCaller :=
  ⟨[.deliver 9, .run 0], seed safeProgram, priorHistory⟩
abbrev wrongActivationCaller : RunCaller :=
  ⟨[.run 99, .unsupported 9], lateInitial, priorHistory⟩
abbrev failedCaller : RunCaller :=
  ⟨lateEvents, { lateInitial with failure := some .wrongActivation }, priorHistory⟩
abbrev blockedCaller : RunCaller :=
  ⟨[.deliver 0], { seed safeProgram with masked := true }, priorHistory⟩
abbrev unregisteredCaller : RunCaller :=
  ⟨[.deliver 0, .run 1], seed unregisteredProgram, priorHistory⟩

end SourceSignalInputs

/-! Exact boundary evidence, independent of the universal safety/refinement claim. -/
namespace SourceSignalEvidence
open CWE CWE.SignalRaceRuntime CWE.SignalSourceBoundary SourceSignalInputs

theorem late_error_retains_partial_effects_trace_suffix_and_both_histories :
  (SourceSignalBound.perform lateCaller.events lateCaller.initial lateCaller.priorHistory).result.evaluation.error = some .unsupportedPrimitive ∧
  (SourceSignalBound.perform lateCaller.events lateCaller.initial lateCaller.priorHistory).result.evaluation.state.primary = 11 ∧
  (SourceSignalBound.perform lateCaller.events lateCaller.initial lateCaller.priorHistory).result.evaluation.state.locals = 6 ∧
  (SourceSignalBound.perform lateCaller.events lateCaller.initial lateCaller.priorHistory).result.evaluation.state.trace.length = 5 ∧
  (SourceSignalBound.perform lateCaller.events lateCaller.initial lateCaller.priorHistory).result.evaluation.remaining = [.run 1] ∧
  (SourceSignalBound.perform lateCaller.events lateCaller.initial lateCaller.priorHistory).result.history.length = 5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem initially_failed_caller_executes_nothing :
  (SourceSignalBound.perform failedCaller.events failedCaller.initial failedCaller.priorHistory).result =
    ⟨⟨failedCaller.initial, some .wrongActivation, failedCaller.events⟩, failedCaller.priorHistory⟩ := rfl

theorem unknown_signal_has_exact_error_and_unexecuted_suffix :
  (SourceSignalBound.perform unknownCaller.events unknownCaller.initial unknownCaller.priorHistory).result.evaluation.error = some .unknownSignal ∧
  (SourceSignalBound.perform unknownCaller.events unknownCaller.initial unknownCaller.priorHistory).result.evaluation.remaining = [.run 0] := ⟨rfl, rfl⟩

theorem masking_blocks_before_entry_and_keeps_the_original_caller :
  (SourceSignalBound.perform blockedCaller.events blockedCaller.initial blockedCaller.priorHistory).caller = blockedCaller ∧
  (SourceSignalBound.perform blockedCaller.events blockedCaller.initial blockedCaller.priorHistory).result.evaluation.error = none ∧
  (SourceSignalBound.perform blockedCaller.events blockedCaller.initial blockedCaller.priorHistory).result.evaluation.state.entries = blockedCaller.initial.entries := ⟨rfl, rfl, rfl⟩

end SourceSignalEvidence
