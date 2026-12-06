import Vulnology.Theories.Material
import Vulnology.Theories.SourceOperands

namespace PointerOffsetSource

open SourceOperands

inductive Operator where
  | add | subtract
  deriving DecidableEq

def Operator.displacement : Operator → Int → Int
  | .add, value => value
  | .subtract, value => -value

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  expression : SourceByteSpan
  operator : String
  base : Operand
  offset : Operand
  deriving DecidableEq, Lean.FromJson

structure Evidence where
  report : Report
  operator : Operator
  offset : Term
  deriving DecidableEq

def Report.read (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-pointer-offset-source/1" then throw .wrongFormat
  if scope.language != "cpp" || report.language != scope.language || report.function != scope.callable ||
      report.declaration.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  if report.target != "x86_64-unknown-linux-gnu" then throw .unsupportedTarget
  readDeclarationHeader source report.declaration
  let (buffer, index) ← match report.declaration.parameters with
    | [buffer, index] => pure (buffer, index)
    | _ => throw .invalidParameters
  if (buffer.type != "unsigned char *" && buffer.type != "const unsigned char *") || index.type != "long long" then
    throw .invalidParameters
  let parametersEnd ← readParameterSites source report.declaration
  let _ ← readSpan source report.expression
  if report.expression.start_byte <= parametersEnd || report.expression.end_byte >= report.declaration.declaration.end_byte then
    throw .invalidOperand
  let operator ← match report.operator with
    | "+" => pure Operator.add
    | "-" => pure Operator.subtract
    | _ => throw .unsupportedOperation
  let _ ← report.base.read source report.expression buffer false
  let offset ← report.offset.read source report.expression index true
  return ⟨report, operator, offset⟩

end PointerOffsetSource
