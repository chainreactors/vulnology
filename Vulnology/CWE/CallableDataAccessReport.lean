import Vulnology.Theories.Material
import Vulnology.CWE.CallableDataAccessSites
import Vulnology.Theories.SourceOperands

namespace CWE.CallableDataAccess.Source

structure Site where
  receiver : SourceOperands.Operand
  method : String
  site : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : SourceDeclaration.Function
  accesses : List Site
  deriving Lean.FromJson

private def Site.read (s : Site) (caller : SourceDeclaration.Function) (source : String)
    (prior : Nat) : Except SourceOperands.Error (Nat × Resource Nat) := do
  let binding ← CheckedInput.require .wrongBinding s.receiver.binding
  let p ← CheckedInput.require .wrongBinding (caller.parameters.find? (fun p => p.site == binding))
  let _ ← s.receiver.read source caller.declaration p false
  let span ← CheckedInput.require .missingSpan s.receiver.span
  if span.start_byte < prior || span.end_byte >= s.site ||
      s.site + s.method.utf8ByteSize >= caller.declaration.end_byte ||
      !SourceByteSpan.identifier source s.site s.method then throw .invalidAccess
  let separator ← SourceOperands.readSpan source ⟨span.end_byte, s.site⟩
  if separator.toList.filter (fun c => !c.isWhitespace) != ['.'] then throw .wrongSpelling
  match p.type with
  | "*database/sql.DB" => return (s.site, .manager binding)
  | "*os.File" => return (s.site, .file binding)
  | _ => throw .unsupportedTarget

/-- The host compiler attests complete AST traversal and resolved method types.
Lean checks the report scope, original byte sites and receiver declarations. -/
def Report.read (r : Report) (scope : SourcePolicy.Scope) (source : String)
    (expectedFormat : String := "witness-data-access-source/1") :
    Except SourceOperands.Error (Sites Nat Nat) := do
  if r.format != expectedFormat then throw .wrongFormat
  if r.language != "go" || r.language != scope.language || r.function != scope.callable ||
      (r.function != r.caller.name && !('.' :: r.caller.name.toList).isSuffixOf r.function.toList) then throw .wrongScope
  if r.source_sha256 != scope.revision then throw .wrongRevision
  SourceOperands.readDeclarationHeader source r.caller
  let mut prior ← SourceOperands.readParameterSites source r.caller
  let mut sites := []
  for s in r.accesses do
    let entry ← s.read r.caller source prior
    sites := entry :: sites
    prior := s.site + s.method.utf8ByteSize
  return sites.reverse

end CWE.CallableDataAccess.Source
