namespace SourceRaceProgram
def program : CWE.SynchronizationRuntime.Mode := .reference
end SourceRaceProgram

namespace SourceSynchronization

open CWE.SynchronizationRuntime

def step (task : CWE.SynchronizationRuntime.Task) (actor : Actor) (state : Machine) : Status × Machine :=
  CWE.SynchronizationRuntime.step .reference task actor state

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  CWE.SynchronizationRuntime.perform .reference available schedule history

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  CWE.SynchronizationRuntime.observeRequest occurrence observed history

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  match observed with
  | none => CWE.SynchronizationRuntime.audited request.occurrence
      (.ok (CWE.SynchronizationRuntime.perform .reference (some request) schedule runtimeHistory)) history
  | some _ => CWE.SynchronizationRuntime.observeExecution .reference request schedule runtimeHistory observed history

end SourceSynchronization

/-! Thin identity capture over one complete existing SourceSynchronization
file. SourceRaceProgram.program is a fixed per-source declaration, not a runtime
mode selector. Each source mapping must prove all four original functions equal
the same program's functions; the declaration alone establishes no semantics. -/
namespace SourceRaceSynchronization

open CWE.SynchronizationRuntime

structure StepCaller where
  task : Task
  actor : Actor
  state : Machine
  deriving DecidableEq

structure RunCaller where
  available : Option Request
  schedule : List Nat
  history : List Audit
  deriving DecidableEq

structure RequestCaller where
  occurrence : Nat
  observed : Option ObservedRequest
  history : List (Nat × ObservationAudit)
  deriving DecidableEq

structure ExecutionCaller where
  request : Request
  schedule : List Nat
  runtimeHistory : List Audit
  observed : Option ObservedExecution
  history : List (Nat × ObservationAudit)
  deriving DecidableEq

structure Bound (Caller Result : Type) where
  program : Mode
  caller : Caller
  result : Result
  deriving DecidableEq

/-- Each original operation is called exactly once. Capture only associates the
original complete caller with that returned value; no runtime is replayed here. -/
def step (task : Task) (actor : Actor) (state : Machine) : Bound StepCaller (Status × Machine) :=
  let result := SourceSynchronization.step task actor state
  ⟨SourceRaceProgram.program,⟨task,actor,state⟩,result⟩

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Bound RunCaller Output :=
  let result := SourceSynchronization.perform available schedule history
  ⟨SourceRaceProgram.program,⟨available,schedule,history⟩,result⟩

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Bound RequestCaller (Except ObservationFailure Request × List (Nat × ObservationAudit)) :=
  let result := SourceSynchronization.observeRequest occurrence observed history
  ⟨SourceRaceProgram.program,⟨occurrence,observed,history⟩,result⟩

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Bound ExecutionCaller (Except ObservationFailure Output × List (Nat × ObservationAudit)) :=
  let result := SourceSynchronization.observeExecution request schedule runtimeHistory observed history
  ⟨SourceRaceProgram.program,⟨request,schedule,runtimeHistory,observed,history⟩,result⟩

end SourceRaceSynchronization

/-! Finite source-call inputs reuse the original complete synchronization
examples. Nonempty old histories include prior errors and blocked attempts. -/
namespace SourceRaceSynchronizationInputs

open CWE.SynchronizationRuntime

abbrev task : Task := CWE.SynchronizationExamples.sharedTask
abbrev cells : Cells := CWE.SynchronizationExamples.zeroCells
abbrev request : Request := CWE.SynchronizationExamples.request
abbrev wrongOwnerRequest : Request := CWE.SynchronizationExamples.wrongOwnerRequest
abbrev rawSerial : List Nat := CWE.SynchronizationExamples.rawSerial
abbrev rawInterleaved : List Nat := CWE.SynchronizationExamples.rawInterleaved
abbrev rawEarly : List Nat := CWE.SynchronizationExamples.rawEarly
abbrev serial : List Actor := CWE.SynchronizationExamples.serial
abbrev rawSerialEarly : List Nat := [0,0,0,0,1,1,1,1]
abbrev serialEarly : List Actor := [.first,.first,.first,.first,.second,.second,.second,.second]

def priorAudit : List Audit :=
  [⟨some 90,none,none,.error .unknownCells⟩,⟨some 91,some 3,some .second,.blocked⟩]

def priorObservationAudit : List (Nat × ObservationAudit) :=
  [(80,.error .unknownState),(81,.observed)]

end SourceRaceSynchronizationInputs

/-! Both complete runs use the same full caller and nonempty original history.
The result inequality prevents program-label differences alone from counting. -/
namespace SourceRaceSynchronizationEvidence
open CWE CWE.SynchronizationRuntime SourceRaceSynchronizationInputs

theorem complete_counterexample :
SourceRaceSynchronization.observeExecution request [0] priorAudit none priorObservationAudit = ⟨.reference,⟨request,[0],priorAudit,none,priorObservationAudit⟩,audited request.occurrence (.ok (perform .reference (some request) [0] priorAudit)) priorObservationAudit⟩ ∧
SourceRaceSynchronization.observeExecution request [0] priorAudit none priorObservationAudit ≠ ⟨.reference,⟨request,[0],priorAudit,none,priorObservationAudit⟩,observeExecution .reference request [0] priorAudit none priorObservationAudit⟩ ∧
(SourceRaceSynchronization.observeExecution request [0] priorAudit none priorObservationAudit).result ≠ observeExecution .reference request [0] priorAudit none priorObservationAudit := by
  refine ⟨rfl,?_,?_⟩
  · intro same
    have constructors := congrArg Prod.fst (congrArg SourceRaceSynchronization.Bound.result same)
    cases constructors
  · intro same
    have constructors := congrArg Prod.fst same
    cases constructors
end SourceRaceSynchronizationEvidence
