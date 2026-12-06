import Vulnology.Theories.Material
import Vulnology.CWE.ObservedBound
import Vulnology.CWE.UnsignedStoreObservation
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.BoundStoreSource

abbrev Input := SourcePolicy.Invocation
abbrev Environment := UnsignedStore.Observation

structure Approval where
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  report : IntegerStoreSource.Report
  role : Option String
  expected : Option Int
  deriving Lean.FromJson

inductive Role where | minimum | maximum

structure Evidence where
  role : Role
  expected : Int
  actual : Int

inductive Failure where
  | source (reason : SourceOperands.Error)
  | observation (reason : UnsignedStore.Failure)
  | unknownApproval | wrongScope | differentUsage | differentOccurrence | differentReport
  | missingRole | notABound | missingBound | unknownEnvironment | unsupportedReceipt
  deriving DecidableEq

private def Approval.read (a : Approval) (input : Input) (report : IntegerStoreSource.Report) :
    Except Failure (Role × Int) := do
  if a.scope != input.toScope then throw .wrongScope
  if input.usage.isEmpty || a.usage != input.usage then throw .differentUsage
  if a.occurrence != input.occurrence then throw .differentOccurrence
  if a.report != report then throw .differentReport
  let role ← match ← CheckedInput.require .missingRole a.role with
    | "minimum" => pure Role.minimum
    | "maximum" => pure Role.maximum
    | _ => throw .notABound
  return (role, ← CheckedInput.require .missingBound a.expected)

def inspect (report : IntegerStoreSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let site ← (report.read input.toScope input.source).mapError Failure.source
  let a ← CheckedInput.require .unknownApproval approval
  let (role, expected) ← a.read input report
  let o ← CheckedInput.require .unknownEnvironment environment
  -- This receipt version attests only pre-decrement and compound subtraction.
  if site.operation != .decrement && site.operation != .subtract then throw .unsupportedReceipt
  (o.check "witness-subtraction-environment/1" input report.expression).mapError Failure.observation
  let update ← (o.readUpdate site.operation).mapError Failure.observation
  return ⟨role, expected, update.after⟩

abbrev Evidence.model (e : Evidence) (use : Option SensitiveUse) := BoundCalculation.observed e.expected e.actual use

def Evidence.violated (e : Evidence) := decide (e.actual = e.expected + 1 ∨ e.actual = e.expected - 1)

theorem Evidence.violated_iff (e : Evidence) : e.violated = true ↔ ∀ use, OffByOne (e.model use) () := by
  simp [violated, model, BoundCalculation.observed_iff]

def assess (report input approval environment) := (inspect report input approval environment).map Evidence.violated

def execute (report input approval environment history) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ e, inspect report input approval environment = .ok e ∧ ∀ use, OffByOne (e.model use) () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.violated_iff

theorem negative_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ e, inspect report input approval environment = .ok e ∧ ¬ (∀ use, OffByOne (e.model use) ()) :=
  CheckedAssessment.negative_iff _ _ _ Evidence.violated_iff

theorem error_iff (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.BoundStoreSource
