import Vulnology.Theories.Material
import Vulnology.Theories.IntegerIncrementSource
import Vulnology.CWE.IntegerIncrementEvaluation
import Vulnology.CWE.CWE128WrapAround
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.UnsignedIncrementSource

abbrev Input := SourcePolicy.Invocation

abbrev representation : IntegerRange := IntegerRange.unsigned64

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : IntegerIncrementSource.Report
  expectation : String
  observation : String
  deriving DecidableEq, Lean.FromJson

/-- Original values at the actual expression evaluation, not the returned value
or the updated parameter after prefix increment. -/
structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  expression : SourceByteSpan
  before : Option Int
  amount : Option Int
  evaluated : Option Bool
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentSource | differentExpression | differentOccurrence
  | unsupportedExpectation | unsupportedObservation
  | unknownBefore | unknownAmount | unexpectedAmount | unsupportedInteger
  | unknownEvaluation | notEvaluated
  deriving DecidableEq

def Approval.read (approval : Approval) (input : Input) (source : IntegerIncrementSource.Evidence) : Except Failure Bool := do
  if approval.format != "witness-unsigned-increment-approval/1" then throw .wrongApprovalFormat
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.report != source.report then throw .differentSource
  if approval.observation != "source-unsigned-increment/1" then throw .unsupportedObservation
  match approval.expectation with
  | "exact" => return false
  | "modular" => return true
  | _ => throw .unsupportedExpectation

def Environment.read (environment : Environment) (input : Input) (source : IntegerIncrementSource.Evidence) : Except Failure Unit := do
  if environment.format != "witness-unsigned-increment-environment/1" then throw .wrongEnvironmentFormat
  if environment.scope != input.toScope then throw .wrongEnvironmentScope
  if environment.usage != input.usage then throw .differentUsage
  if environment.occurrence != input.occurrence then throw .differentOccurrence
  if environment.expression != source.report.expression then throw .differentExpression
  let evaluated ← CheckedInput.require .unknownEvaluation environment.evaluated
  if !evaluated then throw .notEvaluated

structure Evidence where
  source : IntegerIncrementSource.Evidence
  approval : Approval
  environment : Environment
  modular : Bool
  before : Int
  amount : Int
  beforeValid : representation.Contains before
  amountValid : representation.Contains amount

def inspect (report : IntegerIncrementSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  let modular ← approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  environment.read input source
  let before ← CheckedInput.require .unknownBefore environment.before
  let amount ← match source.operation with
    | .add => CheckedInput.require .unknownAmount environment.amount
    | .prefix => do
      if environment.amount.isSome then throw .unexpectedAmount
      pure 1
  if beforeValid : 0 ≤ before ∧ before ≤ representation.upper then
    if amountValid : 0 ≤ amount ∧ amount ≤ representation.upper then
      return ⟨source, approval, environment, modular, before, amount, beforeValid, amountValid⟩
    else throw .unsupportedInteger
  else throw .unsupportedInteger

def Evidence.model (evidence : Evidence) : IntegerIncrement Unit :=
  .wrapping representation evidence.before evidence.amount
    (fun exact result => result = some (if evidence.modular then representation.wrap exact else exact))

def Evidence.violated (evidence : Evidence) : Bool :=
  decide (representation.upper < evidence.before + evidence.amount) && !evidence.modular

theorem Evidence.violated_iff (evidence : Evidence) :
    evidence.violated = true ↔ WrapAroundError evidence.model () := by
  simp only [Evidence.violated, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨above, exactPolicy⟩
    have positive : 0 < evidence.amount := by have := evidence.beforeValid.2; omega
    refine ⟨trivial, rfl, evidence.beforeValid, positive, above,
      some (representation.wrap (evidence.before + evidence.amount)), rfl, rfl, ?_⟩
    change ¬ (some (representation.wrap (evidence.before + evidence.amount)) =
      some (if evidence.modular then representation.wrap (evidence.before + evidence.amount)
        else evidence.before + evidence.amount))
    rw [exactPolicy]
    intro equal
    have bounded := (representation.wrap_in_range (evidence.before + evidence.amount)).2
    have values := Option.some.inj equal
    simp only [Bool.false_eq_true, ↓reduceIte] at values
    omega
  · rintro ⟨_, _, _, _, above, result, produced, _, wrong⟩
    change result = some (representation.wrap (evidence.before + evidence.amount)) at produced
    subst result
    refine ⟨above, ?_⟩
    cases policy : evidence.modular
    · rfl
    · exact False.elim (wrong (by change some _ = some (if evidence.modular then _ else _); rw [policy]; rfl))

def assess (report : IntegerIncrementSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map Evidence.violated

def execute (report : IntegerIncrementSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ WrapAroundError evidence.model () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.violated_iff

theorem negative_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ ¬ WrapAroundError evidence.model () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.violated_iff

theorem assessment_preserves_exact_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (report input approval environment history) :
    (execute report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess report input approval environment⟩] := rfl

end CWE.UnsignedIncrementSource
