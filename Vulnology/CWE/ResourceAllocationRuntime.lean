import Vulnology.CWE.ResourceAllocationModel
import Vulnology.Mod.TypedResourceProtocol
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput

/-! One real typed-heap allocator and release implementation are reused.
Approval, actual checks, pool capacity and tracking are separate inputs/state.
Errors keep partial heap effects, successful events and the first failure.
The outer audit retains the entire evaluation rather than a success label. -/
namespace CWE.ResourceAllocationRuntime

abbrev HeapState := TypedResourceProtocol.State
abbrev Pointer := TypedResourceProtocol.Pointer

inductive Dimension where
  | size | count
  deriving DecidableEq, BEq
inductive Approval where
  | unrestricted
  | bounded (size count : Nat)
  deriving DecidableEq, BEq
inductive Restriction where
  | absent | skipped (configured : Nat) | checked (configured : Nat) | reversed (configured : Nat)
  deriving DecidableEq, BEq

def Restriction.applied : Restriction → Bool
  | .checked _ | .reversed _ => true
  | .absent | .skipped _ => false

def Restriction.permits : Restriction → Nat → Bool
  | .absent, _ | .skipped _, _ => true
  | .checked limit, amount => decide (amount ≤ limit)
  | .reversed limit, amount => decide (limit ≤ amount)

/-- Size follows this target's independent layout catalog. Count has its own
capacity-derived domain: every buffer consumes at least one cell. A pool of
six cells can have four or more one-cell allocations. -/
def supportedAmounts (dimension : Dimension) (capacity : Nat) : List Nat :=
  match dimension with
  | .size => [1,2,3]
  | .count => (List.range capacity).map Nat.succ

def Restriction.sound (restriction : Restriction) (amounts : List Nat) (bound : Nat) : Bool :=
  amounts.all (fun amount => !restriction.permits amount || decide (amount ≤ bound))

structure Program where
  size : Restriction
  count : Restriction
  retainTracking : Bool
  deny : Bool := false
  deriving DecidableEq

def checkedProgram : Program := ⟨.checked 2,.checked 2,true,false⟩
def absentProgram : Program := ⟨.absent,.absent,true,false⟩
def skippedProgram : Program := ⟨.skipped 2,.skipped 2,true,false⟩
def reversedProgram : Program := ⟨.reversed 2,.reversed 1,true,false⟩
def lostTrackingProgram : Program := ⟨.checked 2,.checked 2,false,false⟩
def denyProgram : Program := { checkedProgram with deny := true }

def referenceApprovals : Option (List (Nat × Approval)) := some [(1,.bounded 2 2)]

inductive Failure where
  | missingCommands | missingApprovals | unknownActor | ambiguousActor | missingCapacity
  | sizeLimit (actual : Nat) | countLimit (actual : Nat) | poolCapacity (requested available : Nat)
  | heap (reason : TypedResourceProtocol.Failure)
  | denied
  | missingPeak | invalidPeak
  | missingDemandApprovals | missingExclusions | missingPhases
  | unknownDemandActor | ambiguousDemandActor
  | illegitimateDemand (actor amount : Nat)
  | duplicateDemandActor (actor : Nat) | incompatibleConcurrentDemand (actor : Nat)
  deriving DecidableEq

structure Allocation where
  actor : Nat
  address : Nat
  size : Nat
  lifetime : Nat
  priorCount : Nat
  approval : Approval
  sizeRestriction : Restriction
  countRestriction : Restriction
  deriving DecidableEq

inductive Event where
  | allocated (allocation : Allocation)
  | released (lifetime : Nat)
  | maintained
  deriving DecidableEq

structure State where
  heap : HeapState
  owners : List (Nat × Nat)
  tracked : List Nat
  events : List Event
  errors : List Failure

abbrev initial : State := ⟨TypedResourceProtocol.initial,[],[],[],[]⟩

inductive Command where
  | allocate (actor address size : Nat)
  | release (pointer : Pointer)
  | maintain
  deriving DecidableEq

structure Request where
  occurrence : Nat
  commands : Option (List Command)
  approvals : Option (List (Nat × Approval))
  capacity : Option Nat

def referenceRequest (commands : List Command) : Request :=
  ⟨811,some commands,referenceApprovals,some 6⟩

def pointer (address lifetime size : Nat) : Pointer :=
  ⟨address,lifetime,⟨.structure 1,some size⟩,none⟩

/-- This target's independently documented reusable buffer layouts. Unknown
sizes are errors. No request manufactures a layout, quota, approval or capacity. -/
def heapEnvironment : TypedResourceProtocol.Environment :=
  ⟨some [⟨1,.structure,1,1⟩,⟨2,.structure,2,1⟩,⟨3,.structure,3,1⟩],some []⟩

def used (state : State) : Nat :=
  (state.heap.resources.filter (fun resource => resource.live)).foldl
    (fun total resource => total + resource.words.length) 0

def activeCount (state : State) (actor : Nat) : Nat :=
  (state.heap.resources.filter (fun resource =>
    resource.live && state.owners.contains (resource.lifetime,actor))).length

def fail (state : State) (reason : Failure) : State × Option Failure :=
  ({state with errors := state.errors ++ [reason]},some reason)

def record (state : State) (event : Event) : State × Option Failure :=
  ({state with events := state.events ++ [event]},none)

def approval (entries : Option (List (Nat × Approval))) (actor : Nat) : Except Failure Approval := do
  let table ← CheckedInput.require .missingApprovals entries
  CheckedInput.lookupUnique .unknownActor .ambiguousActor actor table

def dispatch (program : Program) (approvals : Option (List (Nat × Approval)))
    (capacity : Option Nat) (state : State) : Command → State × Option Failure
  | .allocate actor address size =>
    match approval approvals actor with
    | .error reason => fail state reason
    | .ok approved => match CheckedInput.require .missingCapacity capacity with
      | .error reason => fail state reason
      | .ok capacity => match TypedResourceProtocol.layout heapEnvironment size with
        | .error reason => fail state (.heap reason)
        | .ok layout =>
          if program.deny then fail state .denied
          else if program.size.permits size = false then fail state (.sizeLimit size)
          else if program.count.permits (activeCount state actor + 1) = false then
            fail state (.countLimit (activeCount state actor + 1))
          else if capacity < used state + layout.cells then
            fail state (.poolCapacity layout.cells (capacity - used state))
          else
            let actual := TypedResourceProtocol.allocate heapEnvironment state.heap
              ⟨address,.structure 1,size,List.replicate layout.cells 0⟩
            match actual.2 with
            | .originated pointer =>
              let allocation : Allocation := ⟨actor,address,layout.cells,pointer.lifetime,
                activeCount state actor,approved,program.size,program.count⟩
              record { state with
                heap := actual.1
                owners := state.owners ++ [(pointer.lifetime,actor)]
                tracked := state.tracked ++ [pointer.lifetime]} (.allocated allocation)
            | .error reason => fail {state with heap := actual.1} (.heap reason)
            | _ => fail {state with heap := actual.1} (.heap .inconsistentOutcome)
  | .release pointer =>
    let actual := TypedResourceProtocol.release state.heap pointer
    match actual.2 with
    | .released => record { state with
        heap := actual.1
        tracked := state.tracked.filter (fun lifetime => lifetime != pointer.lifetime)}
        (.released pointer.lifetime)
    | .error reason => fail {state with heap := actual.1} (.heap reason)
    | _ => fail {state with heap := actual.1} (.heap .inconsistentOutcome)
  | .maintain => record {state with
      tracked := if program.retainTracking then state.tracked else []} .maintained

def drive (program : Program) (approvals : Option (List (Nat × Approval)))
    (capacity : Option Nat) (state : State) : List Command → State × Option Failure
  | [] => (state,none)
  | command :: rest =>
      let actual := dispatch program approvals capacity state command
      match actual.2 with
      | some reason => (actual.1,some reason)
      | none => drive program approvals capacity actual.1 rest

structure Evaluation where
  state : State
  error : Option Failure

def evaluate (program : Program) (request : Request) : Evaluation :=
  match CheckedInput.require .missingCommands request.commands with
  | .error reason => let actual := fail initial reason; ⟨actual.1,actual.2⟩
  | .ok commands => let actual := drive program request.approvals request.capacity initial commands
                   ⟨actual.1,actual.2⟩

abbrev Audit := AuditedEvaluation.Audit Evaluation
def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    Evaluation × List Audit :=
  AuditedEvaluation.record id request.occurrence (operation request) history

structure PeakScenario where
  approved : Bool
  legitimate : Bool
  jointlyFeasible : Bool
  simultaneousDemand : Nat
  deriving DecidableEq
structure PeakRequest where
  occurrence : Nat
  capacity : Option Nat
  scenario : Option PeakScenario

def assessCapacity (request : PeakRequest) : Except Failure Bool := do
  let capacity ← CheckedInput.require .missingCapacity request.capacity
  let scenario ← CheckedInput.require .missingPeak request.scenario
  if scenario.approved && scenario.legitimate && scenario.jointlyFeasible then
    .ok (decide (capacity < scenario.simultaneousDemand))
  else .error .invalidPeak

abbrev PeakAudit := AuditedEvaluation.Audit (Except Failure Bool)
def executeCapacity (operation : PeakRequest → Except Failure Bool) (request : PeakRequest)
    (history : List PeakAudit) : Except Failure Bool × List PeakAudit :=
  AuditedEvaluation.record id request.occurrence (operation request) history

structure Demand where
  actor : Nat
  amount : Nat
  deriving DecidableEq, BEq

/-- Capacity is read from the very same allocator request. Demand approval
and concurrency constraints are independent tables, not inferred from capacity
or from whether an allocation happens to succeed. -/
structure WorkloadRequest where
  allocation : Request
  demandApprovals : Option (List (Nat × Nat))
  exclusions : Option (List (Nat × Nat))
  phases : Option (List (List Demand))

structure WorkloadObservation where
  capacity : Nat
  phaseDemands : List Nat
  peakDemand : Nat
  insufficient : Bool
  deriving DecidableEq

def validatePhase (approvals : List (Nat × Nat)) (exclusions : List (Nat × Nat)) :
    List Demand → Except Failure Nat
  | [] => .ok 0
  | demand :: rest => do
      let allowed ← CheckedInput.lookupUnique .unknownDemandActor .ambiguousDemandActor
        demand.actor approvals
      if demand.amount = 0 ∨ allowed < demand.amount then
        .error (.illegitimateDemand demand.actor demand.amount)
      else if rest.any (fun other => other.actor == demand.actor) then
        .error (.duplicateDemandActor demand.actor)
      else if rest.any (fun other => exclusions.contains (demand.actor,other.actor) ||
          exclusions.contains (other.actor,demand.actor)) then
        .error (.incompatibleConcurrentDemand demand.actor)
      else
        let remaining ← validatePhase approvals exclusions rest
        .ok (demand.amount + remaining)

def observeWorkload (request : WorkloadRequest) : Except Failure WorkloadObservation := do
  let capacity ← CheckedInput.require .missingCapacity request.allocation.capacity
  let approvals ← CheckedInput.require .missingDemandApprovals request.demandApprovals
  let exclusions ← CheckedInput.require .missingExclusions request.exclusions
  let phases ← CheckedInput.require .missingPhases request.phases
  let demands ← phases.mapM (validatePhase approvals exclusions)
  let peak := demands.foldl max 0
  .ok ⟨capacity,demands,peak,decide (capacity < peak)⟩

abbrev WorkloadAudit := AuditedEvaluation.Audit (Except Failure WorkloadObservation)
def executeWorkload (operation : WorkloadRequest → Except Failure WorkloadObservation)
    (request : WorkloadRequest) (history : List WorkloadAudit) :
    Except Failure WorkloadObservation × List WorkloadAudit :=
  AuditedEvaluation.record id request.allocation.occurrence (operation request) history

def referenceWorkload (capacity : Nat) (phases : List (List Demand))
    (exclusions : List (Nat × Nat) := []) : WorkloadRequest :=
  ⟨{referenceRequest [] with capacity := some capacity},some [(1,3),(2,3)],some exclusions,some phases⟩

end CWE.ResourceAllocationRuntime
