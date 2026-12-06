import Vulnology.CWE.SignalSequenceRace
import Vulnology.Theories.FirstErrorHistory

/-! Source bindings reuse the one signal interpreter and its independent
contracts. A returned first-error result is never replaced by reconstruction.
History.record is a pure state-path reconstruction of the consumed prefix;
perform_consumed_valid proves that it reaches the original returned state. -/
namespace CWE.SignalSourceBoundary

open SignalRaceRuntime

abbrev Evaluation := RaceExecution.Output Machine Event Failure
abbrev History := List (TransitionSystem.History.Move Machine Event)

structure RunResult where
  evaluation : Evaluation
  history : History
  deriving DecidableEq

structure StepCaller where
  state : Machine
  event : Event
  deriving DecidableEq

structure ScheduleCaller where
  events : List Event
  initial : Machine
  deriving DecidableEq

structure RunCaller where
  events : List Event
  initial : Machine
  priorHistory : History
  deriving DecidableEq

structure Bound (Caller Result : Type) where
  program : Config
  caller : Caller
  result : Result
  deriving DecidableEq

/-- Compose the existing result with a proved consumed-prefix path. prior is
retained without assuming it is valid or ends at this call's initial state. -/
def run (config : Config) (events : List Event) (initialState : Machine) (prior : History) : RunResult :=
  let actual := SignalRaceRuntime.perform config events initialState
  ⟨actual, prior ++ SignalRaceRuntime.history config (RaceExecution.consumedEvents events actual) initialState⟩

theorem run_prefix_history (config : Config) (events : List Event) (initialState : Machine) (prior : History) :
    events = RaceExecution.consumedEvents events (run config events initialState prior).evaluation ++
      (run config events initialState prior).evaluation.remaining ∧
    (run config events initialState prior).history = prior ++ SignalRaceRuntime.history config
      (RaceExecution.consumedEvents events (run config events initialState prior).evaluation) initialState ∧
    TransitionSystem.History.Valid (Step config) initialState
      (SignalRaceRuntime.history config (RaceExecution.consumedEvents events (run config events initialState prior).evaluation) initialState)
      (run config events initialState prior).evaluation.state :=
  ⟨RaceExecution.perform_consumed_split _ _ _ _, rfl, RaceExecution.perform_consumed_valid _ _ _ _⟩

/-- Actual source steps replace only the execution relation. The original
delivery, activation and contract fields are retained byte for byte. -/
def execution (advance : Machine → Event → Machine) (config : Config) :
    SignalExecution Machine Event Handler Signal Nat SignalRaceRuntime.Context :=
  { SignalRaceRuntime.execution config with step := RaceExecution.Step advance }

def timing (advance : Machine → Event → Machine) (config : Config) :
    SignalTimingContract (execution advance config) Resource Assumption where
  sensitiveWork := (SignalRaceRuntime.timing config).sensitiveWork
  access := (SignalRaceRuntime.timing config).access
  permitted := (SignalRaceRuntime.timing config).permitted

def control (advance : Machine → Event → Machine) (config : Config) :
    SignalReturnContract (execution advance config) where
  required := (SignalRaceRuntime.control config).required
  allowed := (SignalRaceRuntime.control config).allowed
  transfers := (SignalRaceRuntime.control config).transfers

def cardinality (advance : Machine → Event → Machine) (config : Config) :
    SignalCardinalityContract (execution advance config) Nat Resource where
  requiresAtMostOnce := (SignalRaceRuntime.cardinality config).requiresAtMostOnce
  invocationScope := (SignalRaceRuntime.cardinality config).invocationScope
  performs := (SignalRaceRuntime.cardinality config).performs

def race (advance : Machine → Event → Machine) (config : Config) (initialState : Machine) : Prop :=
  SignalHandlerRace (execution advance config) (timing advance config) (control advance config)
    (cardinality advance config) initialState

theorem original_race (config : Config) (initialState : Machine) :
    race (SignalRaceRuntime.step config) config initialState ↔
      SignalHandlerRace (SignalRaceRuntime.execution config) (SignalRaceRuntime.timing config)
        (SignalRaceRuntime.control config) (SignalRaceRuntime.cardinality config) initialState := Iff.rfl

end CWE.SignalSourceBoundary
