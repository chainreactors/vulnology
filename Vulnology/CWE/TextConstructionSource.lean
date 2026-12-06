import Vulnology.Theories.Material
import Vulnology.CWE.CWE1046ImmutableTextConcatenation
import Vulnology.CWE.StringParameterExpression
import Vulnology.Theories.CheckedAssessment

namespace CWE.TextConstructionSource

open SourceOperands

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : SourceDeclaration.Function
  expression : SourceByteSpan
  operands : List Operand
  deriving DecidableEq, Lean.FromJson

private def Report.read (r : Report) (scope : SourcePolicy.Scope) (source : String) :
    Except SourceOperands.Error TextConstruction := do
  StringParameterExpression.check "witness-text-construction-source/1" r.format r.language r.function r.source_sha256
    r.caller r.expression scope source
  if r.language != "go" && r.language != "typescript" then throw .unsupportedTarget
  let read := StringParameterExpression.operand source r.caller r.expression
  match r.operands with
  | [one] =>
    let (_, span) ← read one
    if span != r.expression then throw .invalidSpan
    return ⟨.reuse, true⟩
  | [left, right] =>
    let (_, a) ← read left
    let (_, b) ← read right
    if a.start_byte != r.expression.start_byte || b.end_byte != r.expression.end_byte then throw .invalidSpan
    let between ← readSpan source ⟨a.end_byte, b.start_byte⟩
    let asciiLayout := fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n'
    if (between.toList.filter fun c => !asciiLayout c) != ['+'] then throw .unsupportedOperation
    return ⟨.concatenate, true⟩
  | _ => throw .invalidOperand

inductive Failure where
  | missingApproval | differentReport | source (reason : SourceOperands.Error)
  deriving DecidableEq

/-- Approval pins the report independently of the selected source and scope. -/
def inspect (report : Report) (scope : SourcePolicy.Scope) (source : String) (approved : Option Report) :
    Except Failure TextConstruction := do
  let expected ← CheckedInput.require .missingApproval approved
  if expected != report then throw .differentReport
  report.read scope source |>.mapError Failure.source

def assess (report scope source approved) :=
  (inspect report scope source approved).map (fun e => decide (CreationOfImmutableTextUsingConcatenation e))

theorem positive_iff (report scope source approved) :
    assess report scope source approved = .ok true ↔
      ∃ e, inspect report scope source approved = .ok e ∧ CreationOfImmutableTextUsingConcatenation e :=
  CheckedAssessment.positive_iff _ _ _ (fun e => decide_eq_true_iff)

theorem negative_iff (report scope source approved) :
    assess report scope source approved = .ok false ↔
      ∃ e, inspect report scope source approved = .ok e ∧ ¬ CreationOfImmutableTextUsingConcatenation e :=
  CheckedAssessment.negative_iff _ _ _ (fun e => decide_eq_true_iff)

theorem error_iff (report scope source approved reason) :
    assess report scope source approved = .error reason ↔ inspect report scope source approved = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.TextConstructionSource
