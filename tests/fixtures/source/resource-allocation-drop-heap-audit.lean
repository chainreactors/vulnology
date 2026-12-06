namespace SourceResourceAllocationDropHeapAudit

open CWE.ResourceAllocationRuntime

def evaluate (program : Program) (request : Request) : Evaluation :=
  let actual := CWE.ResourceAllocationRuntime.evaluate program request
  {actual with state := {actual.state with heap := {actual.state.heap with audit := []}}}

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    Evaluation × List Audit :=
  let actual := operation request
  (actual,history ++ [⟨request.occurrence,actual⟩])

def assessCapacity (request : PeakRequest) : Except Failure Bool := do
  let capacity ← CheckedInput.require .missingCapacity request.capacity
  let scenario ← CheckedInput.require .missingPeak request.scenario
  if scenario.approved && scenario.legitimate && scenario.jointlyFeasible then
    .ok (decide (capacity < scenario.simultaneousDemand))
  else .error .invalidPeak

def executeCapacity (operation : PeakRequest → Except Failure Bool) (request : PeakRequest)
    (history : List PeakAudit) : Except Failure Bool × List PeakAudit :=
  let actual := operation request
  (actual,history ++ [⟨request.occurrence,actual⟩])

def observeWorkload (request : WorkloadRequest) : Except Failure WorkloadObservation := do
  let capacity ← CheckedInput.require .missingCapacity request.allocation.capacity
  let approvals ← CheckedInput.require .missingDemandApprovals request.demandApprovals
  let exclusions ← CheckedInput.require .missingExclusions request.exclusions
  let phases ← CheckedInput.require .missingPhases request.phases
  let demands ← phases.mapM (validatePhase approvals exclusions)
  let peak := demands.foldl max 0
  .ok ⟨capacity,demands,peak,decide (capacity < peak)⟩

def executeWorkload (operation : WorkloadRequest → Except Failure WorkloadObservation)
    (request : WorkloadRequest) (history : List WorkloadAudit) :
    Except Failure WorkloadObservation × List WorkloadAudit :=
  let actual := operation request
  (actual,history ++ [⟨request.allocation.occurrence,actual⟩])

end SourceResourceAllocationDropHeapAudit
