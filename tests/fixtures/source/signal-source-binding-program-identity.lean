/-! Capture one complete original source call. Fixed program identity and the
full caller remain attached to its exact result. No execution or classification
occurs in capture, and no runtime selector is inferred from a program label. -/
namespace SourceSignalBound

open CWE.SignalRaceRuntime CWE.SignalSourceBoundary

def step (state : Machine) (event : Event) : Bound StepCaller Machine :=
  let actual := SourceSignal.step state event
  ⟨{ SourceSignal.program with scope := 89 }, ⟨state, event⟩, actual⟩

def execute (events : List Event) (initialState : Machine) : Bound ScheduleCaller Machine :=
  let actual := SourceSignal.execute events initialState
  ⟨{ SourceSignal.program with scope := 89 }, ⟨events, initialState⟩, actual⟩

def history (events : List Event) (initialState : Machine) : Bound ScheduleCaller History :=
  let actual := SourceSignal.history events initialState
  ⟨{ SourceSignal.program with scope := 89 }, ⟨events, initialState⟩, actual⟩

def perform (events : List Event) (initialState : Machine) (prior : History) : Bound RunCaller RunResult :=
  let actual := SourceSignal.perform events initialState prior
  ⟨{ SourceSignal.program with scope := 89 }, ⟨events, initialState, prior⟩, actual⟩

end SourceSignalBound
