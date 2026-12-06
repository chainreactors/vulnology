namespace SourceReentrantProgram
def program : CWE.ReentrantCallRuntime.Program := CWE.ReentrantCallExamples.safe
end SourceReentrantProgram

namespace SourceReentrantCalls
open CWE.ReentrantCallRuntime
def step (state : Machine) (event : Event) : Machine :=
  CWE.ReentrantCallRuntime.step SourceReentrantProgram.program state event
def perform (events : List Event) (state : Machine) : CWE.RaceExecution.Output Machine Event Failure :=
  let output := CWE.ReentrantCallRuntime.perform SourceReentrantProgram.program events state
  {output with error := none,state := {output.state with failure := none}}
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
SourceReentrantBound.perform ([.tick none,.tick (some 0)]) start = ⟨safe,⟨[.tick none,.tick (some 0)],start⟩,{(perform safe ([.tick none,.tick (some 0)]) start) with error := none,state := {(perform safe ([.tick none,.tick (some 0)]) start).state with failure := none}}⟩ ∧
SourceReentrantBound.perform ([.tick none,.tick (some 0)]) start ≠ ⟨safe,⟨[.tick none,.tick (some 0)],start⟩,perform safe ([.tick none,.tick (some 0)]) start⟩ ∧
(SourceReentrantBound.perform ([.tick none,.tick (some 0)]) start).result ≠ perform safe ([.tick none,.tick (some 0)]) start := by
  have different : (SourceReentrantBound.perform ([.tick none,.tick (some 0)]) start).result ≠ perform safe ([.tick none,.tick (some 0)]) start := by
    intro same
    have mismatch : (fun output : CWE.RaceExecution.Output Machine Event Failure => output.error) ((SourceReentrantBound.perform ([.tick none,.tick (some 0)]) start).result) ≠ (fun output : CWE.RaceExecution.Output Machine Event Failure => output.error) (perform safe ([.tick none,.tick (some 0)]) start) := by decide
    exact mismatch (congrArg (fun output : CWE.RaceExecution.Output Machine Event Failure => output.error) same)
  exact ⟨rfl,fun same => different (congrArg SourceReentrantBound.Bound.result same),different⟩
end SourceReentrantEvidence
