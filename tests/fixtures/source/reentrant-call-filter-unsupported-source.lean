namespace SourceReentrantProgram
def program : CWE.ReentrantCallRuntime.Program := CWE.ReentrantCallExamples.safe
end SourceReentrantProgram

namespace SourceReentrantCalls
open CWE.ReentrantCallRuntime
def step (state : Machine) (event : Event) : Machine :=
  CWE.ReentrantCallRuntime.step SourceReentrantProgram.program state event
def perform (events : List Event) (state : Machine) : CWE.RaceExecution.Output Machine Event Failure :=
  CWE.ReentrantCallRuntime.perform SourceReentrantProgram.program (events.filter fun event => match event with | .tick _ => true | .unsupported _ => false) state
def execute := CWE.RaceExecution.execute step
def history := TransitionSystem.History.record step
end SourceReentrantCalls

namespace SourceReentrantBound

open CWE.ReentrantCallRuntime

structure StepCaller where
  state : Machine
  event : Event
  deriving DecidableEq
structure RunCaller where
  events : List Event
  state : Machine
  deriving DecidableEq
structure Bound (Caller Result : Type) where
  program : Program
  caller : Caller
  result : Result
  deriving DecidableEq

/-- Each original source operation is called once. The whole caller and exact
partial result/error/remaining suffix/history are associated, without replay. -/
def step (state : Machine) (event : Event) : Bound StepCaller Machine :=
  let result := SourceReentrantCalls.step state event
  ⟨SourceReentrantProgram.program,⟨state,event⟩,result⟩
def perform (events : List Event) (state : Machine) :
    Bound RunCaller (CWE.RaceExecution.Output Machine Event Failure) :=
  let result := SourceReentrantCalls.perform events state
  ⟨SourceReentrantProgram.program,⟨events,state⟩,result⟩

end SourceReentrantBound

namespace SourceReentrantEvidence
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallExamples
theorem complete_counterexample :
SourceReentrantBound.perform ([.tick (some 0),.unsupported 99,.tick (some 2)]) start = ⟨safe,⟨[.tick (some 0),.unsupported 99,.tick (some 2)],start⟩,perform safe [.tick (some 0),.tick (some 2)] start⟩ ∧
SourceReentrantBound.perform ([.tick (some 0),.unsupported 99,.tick (some 2)]) start ≠ ⟨safe,⟨[.tick (some 0),.unsupported 99,.tick (some 2)],start⟩,perform safe ([.tick (some 0),.unsupported 99,.tick (some 2)]) start⟩ ∧
(SourceReentrantBound.perform ([.tick (some 0),.unsupported 99,.tick (some 2)]) start).result ≠ perform safe ([.tick (some 0),.unsupported 99,.tick (some 2)]) start := by
  have different : (SourceReentrantBound.perform ([.tick (some 0),.unsupported 99,.tick (some 2)]) start).result ≠ perform safe ([.tick (some 0),.unsupported 99,.tick (some 2)]) start := by
    intro same
    have mismatch : (fun output : CWE.RaceExecution.Output Machine Event Failure => output.error) ((SourceReentrantBound.perform ([.tick (some 0),.unsupported 99,.tick (some 2)]) start).result) ≠ (fun output : CWE.RaceExecution.Output Machine Event Failure => output.error) (perform safe ([.tick (some 0),.unsupported 99,.tick (some 2)]) start) := by decide
    exact mismatch (congrArg (fun output : CWE.RaceExecution.Output Machine Event Failure => output.error) same)
  exact ⟨rfl,fun same => different (congrArg SourceReentrantBound.Bound.result same),different⟩
end SourceReentrantEvidence
