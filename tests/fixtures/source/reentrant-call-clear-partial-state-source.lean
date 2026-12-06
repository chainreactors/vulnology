namespace SourceReentrantProgram
def program : CWE.ReentrantCallRuntime.Program := CWE.ReentrantCallExamples.safe
end SourceReentrantProgram

namespace SourceReentrantCalls
open CWE.ReentrantCallRuntime
def step (state : Machine) (event : Event) : Machine :=
  CWE.ReentrantCallRuntime.step SourceReentrantProgram.program state event
def perform (events : List Event) (state : Machine) : CWE.RaceExecution.Output Machine Event Failure :=
  let output := CWE.ReentrantCallRuntime.perform SourceReentrantProgram.program events state
  match output.error with
  | none => output
  | some _ => {output with state := state}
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
SourceReentrantBound.perform ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start = ⟨safe,⟨(ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)]),start⟩,{(perform safe ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start) with state := start}⟩ ∧
SourceReentrantBound.perform ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start ≠ ⟨safe,⟨(ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)]),start⟩,perform safe ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start⟩ ∧
(SourceReentrantBound.perform ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start).result ≠ perform safe ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start := by
  have different : (SourceReentrantBound.perform ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start).result ≠ perform safe ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start := by
    intro same
    have mismatch : (fun output : CWE.RaceExecution.Output Machine Event Failure => output.state.cells.primary) ((SourceReentrantBound.perform ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start).result) ≠ (fun output : CWE.RaceExecution.Output Machine Event Failure => output.state.cells.primary) (perform safe ((ticks [0,2,2,3,4,4,3,2,2,0] ++ [.unsupported 99,.tick (some 1)])) start) := by decide
    exact mismatch (congrArg (fun output : CWE.RaceExecution.Output Machine Event Failure => output.state.cells.primary) same)
  exact ⟨rfl,fun same => different (congrArg SourceReentrantBound.Bound.result same),different⟩
end SourceReentrantEvidence
