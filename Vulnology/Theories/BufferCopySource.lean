import Vulnology.Theories.Material
import Vulnology.Theories.MemoryAddressSource

namespace BufferCopySource

open SourceOperands

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  loop : SourceByteSpan
  index : SourceDeclaration.Parameter
  storage : SourceByteSpan
  initial : Operand
  condition : SourceByteSpan
  tested : Operand
  length : Operand
  increment : SourceByteSpan
  advanced : Operand
  assignment : SourceByteSpan
  read : MemoryAddressSource.Address
  write : MemoryAddressSource.Address
  deriving DecidableEq, Lean.FromJson

structure Evidence where
  report : Report
  deriving DecidableEq

def Report.readSource (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-buffer-copy-source/1" then throw .wrongFormat
  if scope.language != "cpp" || report.language != scope.language || report.function != scope.callable ||
      report.declaration.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  if report.target != "x86_64-unknown-linux-gnu" then throw .unsupportedTarget
  readDeclarationHeader source report.declaration
  let (destination, original, length) ← match report.declaration.parameters with
    | [destination, original, length] => pure (destination, original, length)
    | _ => throw .invalidParameters
  if destination.type != "unsigned char *" || original.type != "const unsigned char *" ||
      length.type != "unsigned long long" || report.index.type != "unsigned long long" then throw .invalidParameters
  let endOfParameters ← readParameterSites source report.declaration
  for span in [report.loop, report.storage, report.condition, report.increment, report.assignment] do
    let _ ← readSpan source span
  if report.loop.start_byte <= endOfParameters || report.loop.end_byte >= report.declaration.declaration.end_byte ||
      !contained report.loop report.storage || !contained report.loop report.condition ||
      !contained report.loop report.increment || !contained report.loop report.assignment ||
      report.storage.end_byte >= report.condition.start_byte || report.condition.end_byte >= report.increment.start_byte ||
      report.increment.end_byte >= report.assignment.start_byte then throw .invalidOperand
  if report.index.site < report.storage.start_byte ||
      report.index.site + report.index.name.utf8ByteSize >= report.storage.end_byte ||
      !SourceByteSpan.identifier source report.index.site report.index.name ||
      report.declaration.parameters.any (fun parameter => parameter.name == report.index.name) then throw .invalidDeclaration
  let initial ← report.initial.readWithBindingKind "local" source report.storage report.index true
  if initial != .integer 0 then throw .invalidInteger
  let _ ← report.tested.readWithBindingKind "local" source report.condition report.index false
  let _ ← report.length.read source report.condition length false
  let _ ← report.advanced.readWithBindingKind "local" source report.increment report.index false
  if !contained report.assignment report.read.access || !contained report.assignment report.write.access ||
      report.write.access.end_byte >= report.read.access.start_byte then throw .invalidAccess
  let _ ← report.read.read source original report.index "local" false
  let _ ← report.write.read source destination report.index "local" false
  return ⟨report⟩

end BufferCopySource
