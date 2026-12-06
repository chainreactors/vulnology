import Vulnology.Theories.SourceOperands

namespace CWE.StringParameterExpression

open SourceOperands

/-- Bind a reported expression to the selected function and its primitive string
parameters. Compiler reports use physical byte offsets in the pinned revision. -/
def check (expectedFormat format language name revision : String) (caller : SourceDeclaration.Function)
    (expr : SourceByteSpan) (scope : SourcePolicy.Scope) (source : String) : Except Error Unit := do
  if format != expectedFormat then throw .wrongFormat
  if scope.language != language || scope.callable != name || caller.name != name then throw .wrongScope
  if scope.revision != revision then throw .wrongRevision
  readDeclarationHeader source caller
  let afterParams ← readParameterSites source caller
  if caller.parameters.length > 64 || !(caller.parameters.all fun p => p.type == "string") then throw .invalidParameters
  if !contained caller.declaration expr || expr.start_byte ≤ afterParams ||
      expr.end_byte ≥ caller.declaration.end_byte then throw .invalidSpan

def operand (source : String) (caller : SourceDeclaration.Function) (expr : SourceByteSpan) (op : Operand) :
    Except Error (SourceDeclaration.Parameter × SourceByteSpan) := do
  let p ← CheckedInput.require .wrongBinding (caller.parameters.find? fun p => some p.site == op.binding)
  let _ ← op.read source expr p false
  return (p, ← CheckedInput.require .missingSpan op.span)

end CWE.StringParameterExpression
