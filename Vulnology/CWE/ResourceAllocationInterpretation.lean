import Vulnology.CWE.ResourceAllocationRuntime

/-! Exact interpretation of real wrapper transitions into independent control
contracts. An actual mechanism is applied only when the allocation event records
its use for admission. Merely carrying a configured number proves nothing. -/
namespace CWE.ResourceAllocationRuntime

def Allocation.restriction (allocation : Allocation) : Dimension → Restriction
  | .size => allocation.sizeRestriction
  | .count => allocation.countRestriction

def lastAllocation (state : State) : Option Allocation :=
  match state.events.getLast? with
  | some (.allocated allocation) => some allocation
  | _ => none

def allocated (before after : State) : Prop :=
  ∃ allocation, after.events = before.events ++ [.allocated allocation]

def trackingControlled (state : State) : Bool :=
  state.heap.resources.all (fun resource => !resource.live || state.tracked.contains resource.lifetime)

def allocationControlled (capacity : Nat) (allocation : Allocation) : Bool :=
  match allocation.approval with
  | .unrestricted => true
  | .bounded size count =>
      allocation.sizeRestriction.applied && allocation.sizeRestriction.sound (supportedAmounts .size capacity) size &&
      allocation.countRestriction.applied && allocation.countRestriction.sound (supportedAmounts .count capacity) count

def allocationsControlled (capacity : Nat) (state : State) : Bool :=
  state.events.all (fun event => match event with
    | .allocated allocation => allocationControlled capacity allocation
    | _ => true)

def control (program : Program) (approvals : Option (List (Nat × Approval))) (capacity : Nat) :
    LimitedResourceControl State Command Unit where
  protocol := {
    step := fun before command after => before.errors = [] ∧ after = (dispatch program approvals (some capacity) before command).1
    inScope := fun _ _ => True
    controlled := fun state _ => trackingControlled state = true ∧ allocationsControlled capacity state = true }
  initial := initial
  limited := fun _ => True
  allocation := fun before _ after _ => allocated before after
  maintenance := fun before command after _ =>
    command = .maintain ∧ after.events = before.events ++ [.maintained]

def model (program : Program) (approvals : Option (List (Nat × Approval))) (capacity : Nat) :
    AllocationRestriction State Command Unit Nat Unit Dimension Nat where
  control := control program approvals capacity
  reusable := fun _ => True
  allocatesFor := fun before _ after _ actor _ =>
    ∃ allocation, after.events = before.events ++ [.allocated allocation] ∧ allocation.actor = actor
  required := fun _ actor _ dimension bound => ∃ size count,
    approval approvals actor = .ok (.bounded size count) ∧
    bound = (match dimension with | .size => size | .count => count)
  supported := fun _ _ _ dimension amount => amount ∈ supportedAmounts dimension capacity
  quantity := fun amount _ => amount
  applied := fun _ _ after dimension => ∃ allocation,
    lastAllocation after = some allocation ∧ (allocation.restriction dimension).applied = true
  permits := fun _ _ after dimension amount => ∃ allocation,
    lastAllocation after = some allocation ∧ (allocation.restriction dimension).permits amount = true

/-- No execution or observed denial is an input to this predicate. -/
def peakModel (capacity : Nat) (scenario : PeakScenario) : PeakCapacity Unit Unit where
  limited := fun _ => True
  capacity := fun _ => capacity
  approved := fun _ => scenario.approved = true
  legitimate := fun _ => scenario.legitimate = true
  jointlyFeasible := fun _ => scenario.jointlyFeasible = true
  simultaneousDemand := fun _ _ => scenario.simultaneousDemand

/-- Admission evidence comes from the exact workload interpretation. The
validator checks independent demand/concurrency policy, computes sum within a
phase and maximum across phases, and never checks that the pool is adequate. -/
def workloadModel (request : WorkloadRequest) (observation : WorkloadObservation) :
    PeakCapacity Unit Unit where
  limited := fun _ => True
  capacity := fun _ => observation.capacity
  approved := fun _ => observeWorkload request = .ok observation
  legitimate := fun _ => observeWorkload request = .ok observation
  jointlyFeasible := fun _ => observeWorkload request = .ok observation
  simultaneousDemand := fun _ _ => observation.peakDemand

end CWE.ResourceAllocationRuntime
