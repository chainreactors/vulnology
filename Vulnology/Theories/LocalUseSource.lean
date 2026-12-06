import Vulnology.Theories.Material
import Vulnology.Theories.SourceOperands

namespace LocalUseSource

open SourceOperands

structure Assignment where
  span : SourceByteSpan
  target : Operand
  value : Operand
  deriving DecidableEq, Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  declaration : SourceDeclaration.Function
  «local» : SourceDeclaration.Parameter
  storage : SourceByteSpan
  initializer : Option Operand
  assignment : Option Assignment
  use : Operand
  deriving DecidableEq, Lean.FromJson

structure Evidence where
  report : Report
  pointer : Bool
  initialized : Bool
  deriving DecidableEq

def pointerType (spelling : String) : Bool := spelling == "unsigned char *" || spelling == "const unsigned char *"

def readValue (operand : Operand) (source : String) (parent : SourceByteSpan)
    (parameter : SourceDeclaration.Parameter) : Except Error Unit := do
  if operand.kind = "nullptr" then
    let span ← CheckedInput.require .missingSpan operand.span
    let text ← readSpan source span
    if !pointerType parameter.type || operand.binding.isSome || !contained parent span || text != "nullptr" then
      throw .invalidOperand
  else
    let _ ← operand.read source parent parameter (parameter.type == "long long")
    pure ()

/-- Check a complete local-use inventory after its consumer has selected the
report format. Each consumer admits its own parameter and local type pairs. -/
def Report.checkInventory (report : Report) (scope : SourcePolicy.Scope) (source : String)
    (types : String → String → Bool) : Except Error Unit := do
  if scope.language != "cpp" || report.language != scope.language || report.function != scope.callable ||
      report.declaration.name != scope.callable then throw .wrongScope
  if report.source_sha256 != scope.revision then throw .wrongRevision
  if report.target != "x86_64-unknown-linux-gnu" then throw .unsupportedTarget
  readDeclarationHeader source report.declaration
  let parameter ← match report.declaration.parameters with
    | [parameter] => pure parameter
    | _ => throw .invalidParameters
  if !types parameter.type report.local.type then throw .invalidParameters
  let parametersEnd ← readParameterSites source report.declaration
  let _ ← readSpan source report.storage
  if report.storage.start_byte <= parametersEnd || report.storage.end_byte >= report.declaration.declaration.end_byte ||
      report.local.site < report.storage.start_byte || report.local.site + report.local.name.utf8ByteSize > report.storage.end_byte ||
      report.local.name == parameter.name || !SourceByteSpan.identifier source report.local.site report.local.name then
    throw .invalidDeclaration
  let useSpan ← CheckedInput.require .missingSpan report.use.span
  if useSpan.start_byte <= report.storage.end_byte || useSpan.end_byte >= report.declaration.declaration.end_byte then
    throw .invalidOperand
  let _ ← report.use.readWithBindingKind "local" source report.declaration.declaration report.local false
  if let some initializer := report.initializer then
    let span ← CheckedInput.require .missingSpan initializer.span
    if span.start_byte <= report.local.site + report.local.name.utf8ByteSize then throw .invalidOperand
    readValue initializer source report.storage parameter
  if let some assignment := report.assignment then
    let _ ← readSpan source assignment.span
    if assignment.span.start_byte <= report.storage.end_byte || assignment.span.end_byte >= useSpan.start_byte then
      throw .invalidOperand
    let _ ← assignment.target.readWithBindingKind "local" source assignment.span report.local false
    readValue assignment.value source assignment.span parameter

def Report.read (report : Report) (scope : SourcePolicy.Scope) (source : String) : Except Error Evidence := do
  if report.format != "witness-local-use-source/1" then throw .wrongFormat
  report.checkInventory scope source fun parameter localType =>
    (pointerType parameter || parameter == "long long") && localType == parameter
  return ⟨report, pointerType report.local.type, report.initializer.isSome || report.assignment.isSome⟩

end LocalUseSource
