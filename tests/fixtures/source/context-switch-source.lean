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
