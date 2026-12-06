import Vulnology.Theories.Material
import Vulnology.Theories.SourceOperands

namespace IntegerIncrementSource

open SourceOperands

inductive Operation where
  | add | prefix
  deriving DecidableEq

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  expression : SourceByteSpan
  operation : String
  before : Operand
  amount : Option Operand
  deriving DecidableEq, Lean.FromJson

structure Evidence where
  report : Report
  operation : Operation
  deriving DecidableEq

def Report.read (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-integer-increment-source/1" then throw .wrongFormat
  if scope.language != "cpp" || report.language != scope.language || report.function != scope.callable ||
      report.declaration.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  if report.target != "x86_64-unknown-linux-gnu" then throw .unsupportedTarget
  readDeclarationHeader source report.declaration
  let parametersEnd ← readParameterSites source report.declaration
  let _ ← readSpan source report.expression
  if report.expression.start_byte <= parametersEnd || report.expression.end_byte >= report.declaration.declaration.end_byte then
    throw .invalidOperand
  if report.declaration.parameters.any (fun parameter => parameter.type != "unsigned long long") then throw .invalidParameters
  let operation ← match report.operation with
    | "add" => pure Operation.add
    | "prefix" => pure Operation.prefix
    | _ => throw .unsupportedOperation
  match operation, report.declaration.parameters with
  | .add, [before, amount] =>
    let _ ← report.before.read source report.expression before false
    let operand ← CheckedInput.require .missingValue report.amount
    let _ ← operand.read source report.expression amount false
  | .prefix, [before] =>
    let _ ← report.before.read source report.expression before false
    if report.amount.isSome then throw .unexpectedValue
  | _, _ => throw .invalidParameters
  return ⟨report, operation⟩

end IntegerIncrementSource
