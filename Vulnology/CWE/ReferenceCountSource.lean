import Vulnology.Theories.Material
import Vulnology.CWE.UnsignedStoreObservation
import Vulnology.CWE.ReferenceCountObservation
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.ReferenceCountSource

abbrev Input := SourcePolicy.Invocation

/-- Resource and count-storage identities both include their own lifetimes.
The storage slot need not share the lifetime of the resource it manages. -/
structure Identity where
  name : String
  lifetime : Nat
  deriving DecidableEq, Lean.FromJson

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : IntegerStoreSource.Report
  resource : Identity
  counter : Identity
  intended : Option Nat
  observation : String
  occurrence : Option Nat := none
  deriving DecidableEq, Lean.FromJson

/-- Actual pre/post count observations at a completed accounting boundary.
`defined` attests valid source-level evaluation (including valid storage and
absence of undefined data races); `managed` binds the selected storage to
management of the approved resource, and `stable` binds both values and the
optional operand to this isolated operation with no interfering count mutation. Neither
obligation follows from the absence of other assignments in the source. -/
structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  expression : SourceByteSpan
  accountedResource : Option Identity
  counter : Option Identity
  managed : Option Bool
  completed : Option Bool
  defined : Option Bool
  stable : Option Bool
  before : Option Int
  after : Option Int
  amount : Option Int
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentSource | differentExpression | differentOccurrence
  | unknownApprovalOccurrence | differentApprovalOccurrence | unexpectedApprovalOccurrence
  | invalidIdentity | unsupportedObservation | unknownIntended
  | unknownResource | unknownCounter | differentResource | differentResourceLifetime
  | differentCounter | differentCounterLifetime | unknownManagement
  | unknownCompletion | notCompleted | unknownEvaluation | undefinedEvaluation | unknownStability | unstableOperation
  | unknownBefore | unknownAfter | unknownAmount | unexpectedAmount | unsupportedInteger | inconsistentResult
  deriving DecidableEq

/-- Version 1 fixes a count for the named use. Version 2 approves the absolute
count at a single occurrence. A missing occurrence cannot widen a version 2 policy. -/
def Approval.checkOccurrence (approval : Approval) (occurrence : Nat) : Except Failure Unit := do
  match approval.format with
  | "witness-reference-count-approval/1" =>
    if approval.occurrence.isSome then throw .unexpectedApprovalOccurrence
  | "witness-reference-count-approval/2" =>
    let expected ← CheckedInput.require .unknownApprovalOccurrence approval.occurrence
    if expected != occurrence then throw .differentApprovalOccurrence
  | _ => throw .wrongApprovalFormat

theorem Approval.boundOccurrence_iff (approval : Approval) (occurrence : Nat)
    (bound : approval.format = "witness-reference-count-approval/2") :
    approval.checkOccurrence occurrence = .ok () ↔ approval.occurrence = some occurrence := by
  cases observed : approval.occurrence with
  | none => simp [checkOccurrence, bound, observed, CheckedInput.require, Bind.bind, Except.bind, MonadExceptOf.throw]
  | some expected =>
    by_cases same : expected = occurrence <;>
      simp [checkOccurrence, bound, observed, CheckedInput.require, Bind.bind, Except.bind, same, MonadExceptOf.throw] <;> rfl

def Approval.read (approval : Approval) (input : Input) (source : IntegerStoreSource.Evidence) : Except Failure Nat := do
  approval.checkOccurrence input.occurrence
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.report != source.report then throw .differentSource
  if approval.resource.name.isEmpty || approval.counter.name.isEmpty then throw .invalidIdentity
  if approval.observation != "source-reference-count-store/1" then throw .unsupportedObservation
  CheckedInput.require .unknownIntended approval.intended

private def Failure.ofStore : UnsignedStore.Failure → Failure
  | .wrongEnvironmentFormat => .wrongEnvironmentFormat
  | .wrongEnvironmentScope => .wrongEnvironmentScope
  | .differentUsage => .differentUsage
  | .differentOccurrence => .differentOccurrence
  | .differentExpression => .differentExpression
  | .unknownCompletion => .unknownCompletion
  | .notCompleted => .notCompleted
  | .unknownEvaluation => .unknownEvaluation
  | .undefinedEvaluation => .undefinedEvaluation
  | .unknownStability => .unknownStability
  | .unstableOperation => .unstableOperation
  | .unknownBefore => .unknownBefore
  | .unknownAfter => .unknownAfter
  | .unknownAmount => .unknownAmount
  | .unexpectedAmount => .unexpectedAmount
  | .unsupportedInteger => .unsupportedInteger
  | .inconsistentResult => .inconsistentResult

def Environment.store (environment : Environment) : UnsignedStore.Observation :=
  ⟨environment.format, environment.scope, environment.usage, environment.occurrence, environment.expression,
    environment.completed, environment.defined, environment.stable, environment.before, environment.after, environment.amount⟩

def Environment.read (environment : Environment) (input : Input) (source : IntegerStoreSource.Evidence) : Except Failure Unit :=
  (environment.store.check "witness-reference-count-environment/1" input source.report.expression).mapError Failure.ofStore

def readUnsigned (value : Int) : Except Failure Int :=
  (UnsignedStore.readUnsigned value).mapError Failure.ofStore

structure Evidence where
  source : IntegerStoreSource.Evidence
  approval : Approval
  environment : Environment
  intended : Nat
  before : Int
  after : Int
  managed : Bool

def inspect (report : IntegerStoreSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  let intended ← approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  environment.read input source
  let resource ← CheckedInput.require .unknownResource environment.accountedResource
  if resource.name != approval.resource.name then throw .differentResource
  if resource.lifetime != approval.resource.lifetime then throw .differentResourceLifetime
  let counter ← CheckedInput.require .unknownCounter environment.counter
  if counter.name != approval.counter.name then throw .differentCounter
  if counter.lifetime != approval.counter.lifetime then throw .differentCounterLifetime
  let managed ← CheckedInput.require .unknownManagement environment.managed
  let update ← (environment.store.readUpdate source.operation).mapError Failure.ofStore
  return ⟨source, approval, environment, intended, update.before, update.after, managed⟩

def Evidence.observed (evidence : Evidence) : ReferenceCounting.Observation Identity :=
  ⟨evidence.approval.resource, evidence.approval.resource, evidence.before, evidence.after,
    evidence.intended, evidence.managed, true, true⟩

def assess (report : IntegerStoreSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map (fun evidence => evidence.observed.violated)

def execute (report : IntegerStoreSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        ImproperReferenceCountUpdate evidence.observed.model :=
  CheckedAssessment.positive_iff _ _ _ (fun evidence => evidence.observed.violated_iff)

theorem negative_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        ¬ ImproperReferenceCountUpdate evidence.observed.model :=
  CheckedAssessment.negative_iff _ _ _ (fun evidence => evidence.observed.violated_iff)

theorem assessment_preserves_exact_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (report input approval environment history) :
    (execute report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess report input approval environment⟩] := rfl

end CWE.ReferenceCountSource
