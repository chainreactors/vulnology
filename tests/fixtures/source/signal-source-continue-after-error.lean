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
  ⟨⟨CWE.RaceExecution.execute (CWE.SignalRaceRuntime.activeStep program) events initialState, none, []⟩, prior ++ TransitionSystem.History.record (CWE.SignalRaceRuntime.activeStep program) events initialState⟩

end SourceSignal
