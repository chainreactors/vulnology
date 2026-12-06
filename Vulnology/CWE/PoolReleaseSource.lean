import Vulnology.Theories.Material
import Vulnology.CWE.ResourceReleaseObservation
import Vulnology.CWE.BufferAccessSource

namespace CWE.PoolReleaseSource

abbrev Input := SourcePolicy.Invocation

/-- The storage allocation, slot and current lease generation together
identify a software pool resource, even after the slot is reassigned. -/
structure Lease where
  storage : BufferSource.Identity
  slot : Nat
  generation : Nat
  deriving DecidableEq, Lean.FromJson

structure UsePlan where
  lease : Lease
  occurrence : Nat
  users : List String
  complete : Bool
  deriving Lean.FromJson

/-- The approved byte is the authoritative state of this pool slot. Its two
distinct encodings specify what actually makes the slot available for reuse. -/
structure Approval where
  format : String
  access : BufferAccessSource.Approval
  slot : Nat
  held : Nat
  available : Nat
  plan : Option UsePlan
  deriving Lean.FromJson

/-- A committed, isolated write with a valid evaluation and an immediately
preceding byte observation for the same slot and lease at this occurrence. -/
structure Environment where
  format : String
  access : BufferAccessSource.Environment
  generation : Option Nat
  committed : Option Bool
  before : Option Nat
  deriving Lean.FromJson

inductive Failure where
  | access (reason : BufferAccessSource.Failure)
  | wrongApprovalFormat | wrongEnvironmentFormat | invalidEncoding | invalidSlot | differentSlot | expectedWrite
  | unknownGeneration | unknownCommit | unconfirmedCommit | unknownBefore | unsupportedState
  | unknownPlan | differentLease | differentPlanOccurrence | emptyActor | incompletePlan
  deriving DecidableEq

structure Evidence where
  access : BufferAccessSource.Evidence
  observed : ReleaseObservation Lease String

def inspect (report : MemoryAccessSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let approval ← CheckedInput.require (.access .unknownApproval) approval
  let environment ← CheckedInput.require (.access .unknownEnvironment) environment
  let access ← (BufferAccessSource.inspect report input (some approval.access) (some environment.access)).mapError Failure.access
  if approval.format != "witness-pool-release-approval/1" then throw .wrongApprovalFormat
  if environment.format != "witness-pool-release-environment/1" then throw .wrongEnvironmentFormat
  if approval.held == approval.available || approval.held > 255 || approval.available > 255 then throw .invalidEncoding
  if approval.slot ≥ access.approval.extent then throw .invalidSlot
  if access.offset != (approval.slot : Int) then throw .differentSlot
  if access.source.operation != .write then throw .expectedWrite
  let generation ← CheckedInput.require .unknownGeneration environment.generation
  let committed ← CheckedInput.require .unknownCommit environment.committed
  if !committed then throw .unconfirmedCommit
  let before ← CheckedInput.require .unknownBefore environment.before
  let after ← CheckedInput.require (.access .unknownValue) access.event.value
  let known := fun b => b == approval.held || b == approval.available
  if !(known before && known after) then throw .unsupportedState
  let released := before == approval.held && after == approval.available
  let lease : Lease := ⟨access.event.buffer, approval.slot, generation⟩
  let plan ← CheckedInput.require .unknownPlan approval.plan
  if plan.lease != lease then throw .differentLease
  if plan.occurrence != input.occurrence then throw .differentPlanOccurrence
  if plan.users.any String.isEmpty then throw .emptyActor
  if released && plan.users.isEmpty && !plan.complete then throw .incompletePlan
  return ⟨access, ⟨lease, input.occurrence, released, plan.users⟩⟩

def assess (report : MemoryAccessSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map (fun evidence => evidence.observed.violated)

def execute (report : MemoryAccessSource.Report) (input : Input) (approval : Option Approval) (environment : Option Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ evidence.observed.premature :=
  CheckedAssessment.positive_iff _ _ _ (fun evidence => evidence.observed.violated_iff)

theorem negative_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ ¬ evidence.observed.premature :=
  CheckedAssessment.negative_iff _ _ _ (fun evidence => evidence.observed.violated_iff)

theorem positive_phase_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ evidence.observed.wrongPhase :=
  CheckedAssessment.positive_iff _ _ _ (fun evidence => evidence.observed.wrongPhase_iff)

theorem negative_phase_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ ¬ evidence.observed.wrongPhase :=
  CheckedAssessment.negative_iff _ _ _ (fun evidence => evidence.observed.wrongPhase_iff)

theorem assessment_preserves_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.PoolReleaseSource
