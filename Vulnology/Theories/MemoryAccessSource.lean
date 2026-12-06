import Vulnology.Theories.Material
import Vulnology.Theories.MemoryAddressSource

namespace MemoryAccessSource

abbrev Operand := SourceOperands.Operand
abbrev Term := SourceOperands.Term
abbrev Error := SourceOperands.Error
abbrev signed64 := SourceOperands.signed64
abbrev readSpan := SourceOperands.readSpan
abbrev contained := SourceOperands.contained

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  operation : String
  addressing : String
  access : SourceByteSpan
  base : Operand
  offset : Operand
  value : Option Operand
  deriving DecidableEq, Lean.FromJson

inductive Operation where
  | read | write
  deriving DecidableEq

structure Evidence where
  report : Report
  operation : Operation
  offset : Term
  value : Option Term
  deriving DecidableEq

/-- Grammar, complete body selection and symbol resolution belong to the
recorded compiler. The proof rechecks byte identities, types and operands;
neither this report nor a valid source hash attests an actual access. -/
def Report.read (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-memory-access-source/1" then throw .wrongFormat
  if scope.language != "cpp" || report.language != scope.language || report.function != scope.callable ||
      report.declaration.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  if report.target != "x86_64-unknown-linux-gnu" then throw .unsupportedTarget
  let declaration := report.declaration
  SourceOperands.readDeclarationHeader source declaration
  let (operation, buffer, index, valueParameter) ← match report.operation, declaration.parameters with
    | "read", [buffer, index] => pure (Operation.read, buffer, index, none)
    | "write", [buffer, index, value] => pure (Operation.write, buffer, index, some value)
    | "read", _ | "write", _ => throw .invalidParameters
    | _, _ => throw .unsupportedOperation
  if (buffer.type != "unsigned char *" && (operation != .read || buffer.type != "const unsigned char *")) ||
      index.type != "long long" || valueParameter.any (fun parameter => parameter.type != "unsigned char") then
    throw .invalidParameters
  let endOfParameters ← SourceOperands.readParameterSites source declaration
  let _ ← readSpan source report.access
  if report.access.start_byte <= endOfParameters || report.access.end_byte >= declaration.declaration.end_byte then throw .invalidAccess
  let address : MemoryAddressSource.Address := ⟨report.access, report.addressing, report.base, report.offset⟩
  let offset ← address.read source buffer index
  let value ← match operation, report.value, valueParameter with
    | .read, none, none => pure none
    | .write, some operand, some parameter => do
      let term ← operand.read source declaration.declaration parameter true
      let span ← CheckedInput.require .missingSpan operand.span
      if span.start_byte <= report.access.end_byte then throw .invalidOperand
      match term with
      | .integer number => if number < 0 || number > 255 then throw .unsupportedInteger
      | .parameter _ => pure ()
      pure (some term)
    | .write, none, _ => throw .missingValue
    | _, _, _ => throw .unexpectedValue
  return ⟨report, operation, offset, value⟩

end MemoryAccessSource
