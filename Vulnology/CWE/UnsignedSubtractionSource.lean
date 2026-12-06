import Vulnology.Theories.Material
import Vulnology.CWE.IntegerSubtractionEvaluation
import Vulnology.CWE.UnsignedStoreObservation
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.UnsignedSubtractionSource

abbrev Input := SourcePolicy.Invocation
abbrev Environment := UnsignedStore.Observation

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : IntegerStoreSource.Report
  expectation : Option String
  deriving Lean.FromJson

inductive Expectation where | exact | modular | checked

def Expectation.result (policy : Expectation) (value : Int) : Option Int :=
  match policy with
  | .exact => some value
  | .modular => some (IntegerRange.unsigned64.wrap value)
  | .checked => IntegerEvaluation.checkedValue IntegerRange.unsigned64 value

inductive Failure where
  | source (reason : SourceOperands.Error)
  | observation (reason : UnsignedStore.Failure)
  | unknownApproval | unknownEnvironment | wrongApprovalFormat | wrongApprovalScope
  | emptyUsage | differentUsage | differentSource | unknownExpectation | unsupportedExpectation | notSubtraction
  deriving DecidableEq

def Approval.read (a : Approval) (input : Input) (report : IntegerStoreSource.Report) : Except Failure Expectation := do
  if a.format != "witness-subtraction-approval/1" then throw .wrongApprovalFormat
  if a.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if a.usage != input.usage then throw .differentUsage
  if a.report != report then throw .differentSource
  match ← CheckedInput.require .unknownExpectation a.expectation with
  | "exact" => return .exact
  | "modular" => return .modular
  | "checked" => return .checked
  | _ => throw .unsupportedExpectation

structure Evidence where
  left : Int
  right : Int
  after : Int
  expectation : Expectation
  stored : after = IntegerRange.unsigned64.wrap (left - right)

def inspect (report : IntegerStoreSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let a ← CheckedInput.require .unknownApproval approval
  let policy ← a.read input report
  let o ← CheckedInput.require .unknownEnvironment environment
  (o.check "witness-subtraction-environment/1" input report.expression).mapError Failure.observation
  match source.operation with
  | .subtract =>
    let update ← (o.readUpdate .subtract).mapError Failure.observation
    return ⟨update.before, update.amount, update.after, policy, update.stored⟩
  | .decrement =>
    let update ← (o.readUpdate .decrement).mapError Failure.observation
    return ⟨update.before, 1, update.after, policy, update.stored⟩
  | _ => throw .notSubtraction

def Evidence.model (e : Evidence) : IntegerSubtraction Unit :=
  IntegerSubtraction.wrapping IntegerRange.unsigned64 e.left e.right (fun exact result =>
    result = e.expectation.result exact) false

def Evidence.violated (e : Evidence) : Bool :=
  decide (e.left - e.right < IntegerRange.unsigned64.lower ∧ some e.after ≠ e.expectation.result (e.left - e.right))

theorem Evidence.violated_iff (e : Evidence) : e.violated = true ↔ IntegerUnderflow e.model () := by
  rw [Evidence.model, IntegerSubtraction.wrapping_iff]
  simp [violated, e.stored]

def assess (report input approval environment) :=
  (inspect report input approval environment).map Evidence.violated

def execute (report input approval environment history) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ e, inspect report input approval environment = .ok e ∧ IntegerUnderflow e.model () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.violated_iff

theorem negative_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ e, inspect report input approval environment = .ok e ∧ ¬ IntegerUnderflow e.model () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.violated_iff

theorem error_iff (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.UnsignedSubtractionSource
