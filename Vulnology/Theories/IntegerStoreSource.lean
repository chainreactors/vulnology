import Vulnology.Theories.Material
import Vulnology.Theories.MemoryAddressSource

namespace IntegerStoreSource

open SourceOperands

inductive Operation where
  | increment | decrement | add | subtract | assign
  deriving DecidableEq

def Operation.hasAmount : Operation → Bool
  | .increment | .decrement => false
  | .add | .subtract | .assign => true

def Operation.exact (operation : Operation) (before amount : Int) : Int :=
  match operation with
  | .increment => before + 1
  | .decrement => before - 1
  | .add => before + amount
  | .subtract => before - amount
  | .assign => amount

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  expression : SourceByteSpan
  operation : String
  address : MemoryAddressSource.Address
  amount : Option Operand
  deriving DecidableEq, Lean.FromJson

structure Evidence where
  report : Report
  operation : Operation
  deriving DecidableEq

def Report.read (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-integer-store-source/1" then throw .wrongFormat
  if scope.language != "cpp" || report.language != scope.language || report.function != scope.callable ||
      report.declaration.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  if report.target != "x86_64-unknown-linux-gnu" then throw .unsupportedTarget
  readDeclarationHeader source report.declaration
  let parametersEnd ← readParameterSites source report.declaration
  let _ ← readSpan source report.expression
  if report.expression.start_byte <= parametersEnd || report.expression.end_byte >= report.declaration.declaration.end_byte ||
      !contained report.expression report.address.access then throw .invalidAccess
  let operation ← match report.operation with
    | "increment" => pure Operation.increment
    | "decrement" => pure Operation.decrement
    | "add" => pure Operation.add
    | "subtract" => pure Operation.subtract
    | "assign" => pure Operation.assign
    | _ => throw .unsupportedOperation
  let (pointer, amountParameter) ← match report.declaration.parameters with
    | [pointer] =>
      if operation.hasAmount then throw .invalidParameters
      pure (pointer, none)
    | [pointer, amount] =>
      if !operation.hasAmount || amount.type != "unsigned long long" then throw .invalidParameters
      pure (pointer, some amount)
    | _ => throw .invalidParameters
  if pointer.type != "unsigned long long *" then throw .invalidParameters
  let _ ← report.address.readDirect source pointer
  match amountParameter, report.amount with
  | some parameter, some operand =>
    let _ ← operand.read source report.expression parameter false
    pure ()
  | some _, none => throw .missingValue
  | none, some _ => throw .unexpectedValue
  | none, none => pure ()
  return ⟨report, operation⟩

end IntegerStoreSource
