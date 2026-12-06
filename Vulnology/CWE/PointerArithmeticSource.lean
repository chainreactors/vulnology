import Vulnology.Theories.Material
import Vulnology.Theories.PointerOffsetSource
import Vulnology.CWE.PointerOffsetProtocol
import Vulnology.CWE.BufferPositionRange
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.PointerArithmeticSource

open PointerExpressionProtocol

abbrev Input := SourcePolicy.Invocation

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : PointerOffsetSource.Report
  allocation : Nat
  extent : Nat
  intended : BufferPositionRange
  observation : String
  deriving DecidableEq, Lean.FromJson

/-- The host independently attests evaluation of the selected arithmetic
expression and its original operands. No post-UB pointer value is supplied. -/
structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  expression : SourceByteSpan
  pointer : Option Pointer
  index : Option Int
  evaluated : Option Bool
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentSource | differentExpression | differentOccurrence
  | differentAllocation | differentExtent | unsupportedStride | invalidBase
  | unsupportedInteger | unsupportedExtent | invalidIntendedRange | unsupportedObservation
  | unknownPointer | unknownIndex | unknownEvaluation | notEvaluated
  | execution (reason : PointerExpressionProtocol.Failure)
  | unexpectedOutcome
  deriving DecidableEq

def Approval.read (approval : Approval) (input : Input) (source : PointerOffsetSource.Evidence) : Except Failure Unit := do
  if approval.format != "witness-pointer-offset-approval/1" then throw .wrongApprovalFormat
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.report != source.report then throw .differentSource
  if approval.extent > 9223372036854775807 then throw .unsupportedExtent
  if approval.intended.start < 0 || approval.intended.start + approval.intended.extent > approval.extent then
    throw .invalidIntendedRange
  if approval.observation != "source-pointer-arithmetic/1" then throw .unsupportedObservation

def Environment.read (environment : Environment) (input : Input) (source : PointerOffsetSource.Evidence) : Except Failure Unit := do
  if environment.format != "witness-pointer-offset-environment/1" then throw .wrongEnvironmentFormat
  if environment.scope != input.toScope then throw .wrongEnvironmentScope
  if environment.usage != input.usage then throw .differentUsage
  if environment.occurrence != input.occurrence then throw .differentOccurrence
  if environment.expression != source.report.expression then throw .differentExpression
  let evaluated ← CheckedInput.require .unknownEvaluation environment.evaluated
  if !evaluated then throw .notEvaluated

structure Evidence where
  source : PointerOffsetSource.Evidence
  approval : Approval
  environment : Environment
  pointer : Pointer
  amount : Int
  outcome : Outcome
  actual : Actual uncheckedBytes ⟨8⟩ ⟨environment.occurrence, .advanceBytes pointer amount⟩
    (.advanced pointer amount 1) outcome

def inspect (report : PointerOffsetSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  environment.read input source
  let pointer ← CheckedInput.require .unknownPointer environment.pointer
  if pointer.allocation != approval.allocation then throw .differentAllocation
  if pointer.extent != approval.extent then throw .differentExtent
  if pointer.stride != 1 then throw .unsupportedStride
  if !Valid pointer then throw .invalidBase
  let index ← CheckedInput.require .unknownIndex environment.index
  if !SourceOperands.signed64 index then throw .unsupportedInteger
  let amount := source.operator.displacement (SourceOperands.Term.value index source.offset)
  if !SourceOperands.signed64 amount || !SourceOperands.signed64 (pointer.offset + amount) then throw .unsupportedInteger
  match actual : run uncheckedBytes ⟨8⟩ ⟨environment.occurrence, .advanceBytes pointer amount⟩ with
  | .executed ⟨event, outcome⟩ =>
    have same : event = .advanced pointer amount 1 := run_advance_event actual
    return ⟨source, approval, environment, pointer, amount, outcome, by
      rw [← same]
      exact actual⟩
  | .error reason => throw (.execution reason)
  | .returned _ => throw .unexpectedOutcome

def Evidence.model (evidence : Evidence) : PointerOffset Unit Pointer :=
  offsetModel uncheckedBytes ⟨8⟩ ⟨evidence.environment.occurrence, .advanceBytes evidence.pointer evidence.amount⟩
    (fun _ => evidence.approval.intended.Permitted)

def Evidence.violated (evidence : Evidence) : Bool :=
  decide (¬ evidence.approval.intended.Permitted (evidence.pointer.offset + evidence.amount))

theorem Evidence.violated_iff (evidence : Evidence) :
    evidence.violated = true ↔ OutOfRangePointerOffset evidence.model () := by
  simp only [Evidence.violated, decide_eq_true_eq]
  constructor
  · intro outside
    refine ⟨trivial, evidence.pointer, evidence.amount, 1, ⟨evidence.outcome, evidence.actual⟩,
      (actual_advance_operands evidence.actual).2.2, ?_⟩
    simpa [Evidence.model, offsetModel, PointerOffset.target] using outside
  · rintro ⟨_, pointer, amount, stride, ⟨outcome, actual⟩, _, outside⟩
    obtain ⟨action, scale, _⟩ := actual_advance_operands actual
    change Action.advanceBytes evidence.pointer evidence.amount = .advanceBytes pointer amount at action
    cases action
    simp only [uncheckedBytes, Bool.false_eq_true, ↓reduceIte] at scale
    subst stride
    simpa [Evidence.model, offsetModel, PointerOffset.target] using outside

def assess (report : PointerOffsetSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map Evidence.violated

def execute (report : PointerOffsetSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ OutOfRangePointerOffset evidence.model () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.violated_iff

theorem negative_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ ¬ OutOfRangePointerOffset evidence.model () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.violated_iff

theorem assessment_preserves_exact_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (report input approval environment history) :
    (execute report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess report input approval environment⟩] := rfl

end CWE.PointerArithmeticSource
