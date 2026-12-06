import Vulnology.Theories.Material
import Vulnology.Theories.LocalUseSource
import Vulnology.CWE.UninitializedPointerObservation
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.LocalInitializationSource

abbrev Input := SourcePolicy.Invocation

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : LocalUseSource.Report
  activation : Nat
  observation : String
  deriving DecidableEq, Lean.FromJson

/-- Activation identifies the local storage lifetime, not a reusable address.
Evaluation and initialization observation are independently required. No native
value or pointee access is inferred from either fact. -/
structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  activation : Option Nat
  site : Nat
  use : SourceOperands.Operand
  initialized : Option Bool
  evaluated : Option Bool
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentSource | differentUse | differentOccurrence | differentLocal | differentActivation
  | unsupportedObservation | unknownActivation | unknownInitialization | inconsistentInitialization
  | unknownEvaluation | notEvaluated
  deriving DecidableEq

def Approval.read (approval : Approval) (input : Input) (source : LocalUseSource.Evidence) : Except Failure Unit := do
  if approval.format != "witness-local-initialization-approval/1" then throw .wrongApprovalFormat
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.report != source.report then throw .differentSource
  if approval.observation != "source-local-value-use/1" then throw .unsupportedObservation

def Environment.read (environment : Environment) (input : Input) (source : LocalUseSource.Evidence)
    (expectedActivation : Nat) : Except Failure Nat := do
  if environment.format != "witness-local-initialization-environment/1" then throw .wrongEnvironmentFormat
  if environment.scope != input.toScope then throw .wrongEnvironmentScope
  if environment.usage != input.usage then throw .differentUsage
  if environment.occurrence != input.occurrence then throw .differentOccurrence
  if environment.site != source.report.local.site then throw .differentLocal
  if environment.use != source.report.use then throw .differentUse
  let activation ← CheckedInput.require .unknownActivation environment.activation
  if activation != expectedActivation then throw .differentActivation
  let evaluated ← CheckedInput.require .unknownEvaluation environment.evaluated
  if !evaluated then throw .notEvaluated
  let initialized ← CheckedInput.require .unknownInitialization environment.initialized
  if initialized != source.initialized then throw .inconsistentInitialization
  return activation

structure Evidence where
  source : LocalUseSource.Evidence
  activation : Nat
  occurrence : Nat

def inspect (report : LocalUseSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  let activation ← environment.read input source approval.activation
  return ⟨source, activation, input.occurrence⟩

abbrev Evidence.slot (evidence : Evidence) : Nat × Nat := (evidence.activation, evidence.source.report.local.site)

def Evidence.observed (evidence : Evidence) : InitializationUse.Observation (Nat × Nat) :=
  ⟨evidence.slot, evidence.occurrence,
    some (if evidence.source.initialized then .initialized else .uninitialized), true, !evidence.source.initialized⟩

abbrev Evidence.model (evidence : Evidence) := evidence.observed.model

def Evidence.isPointer (evidence : Evidence) (resource : Nat × Nat) : Prop :=
  resource = evidence.slot ∧ evidence.source.pointer = true

def Evidence.violated (evidence : Evidence) : Bool := evidence.source.pointer && !evidence.source.initialized

theorem Evidence.violated_iff (evidence : Evidence) : evidence.violated = true ↔
    AccessOfUninitializedPointer evidence.model evidence.isPointer () := by
  rw [InitializationUse.Observation.pointer_iff]
  cases pointer : evidence.source.pointer <;> cases initialized : evidence.source.initialized <;>
    simp [violated, observed, isPointer, pointer, initialized]

def assess (report : LocalUseSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map Evidence.violated

def execute (report : LocalUseSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        AccessOfUninitializedPointer evidence.model evidence.isPointer () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.violated_iff

theorem negative_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        ¬ AccessOfUninitializedPointer evidence.model evidence.isPointer () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.violated_iff

theorem assessment_preserves_exact_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (report input approval environment history) :
    (execute report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess report input approval environment⟩] := rfl

end CWE.LocalInitializationSource
