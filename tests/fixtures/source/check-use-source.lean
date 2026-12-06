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
