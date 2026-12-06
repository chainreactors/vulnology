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
