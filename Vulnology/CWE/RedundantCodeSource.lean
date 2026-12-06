import Vulnology.CWE.CWE1041RedundantCode
import Vulnology.Theories.SourceBodyTokens

namespace CWE.RedundantCode.Source

open SourceBodyTokens (Inventory LocatedToken)

structure Pair where
  language : String
  revision : String
  left : String
  right : String
  text : String

inductive Error where
  | wrongFormat (found : String)
  | unsupportedLanguage (found : String)
  | wrongLanguage (found : String)
  | wrongRevision (found : String)
  | wrongCallable (expected found : String)
  | sameCallable (name : String)
  | overlappingBodies
  | invalidBody (callable : String) (error : SourceBodyTokens.Error)
  deriving DecidableEq

private def fragment (report : Inventory) (pair : Pair) (name : String) :
    Except Error (Fragment String LocatedToken) := do
  if report.format != "witness-halstead-source/1" then throw (.wrongFormat report.format)
  if report.language != pair.language then throw (.wrongLanguage report.language)
  if report.source_sha256 != pair.revision then throw (.wrongRevision report.source_sha256)
  if report.function != name then throw (.wrongCallable name report.function)
  let code ← (report.read pair.text true).mapError (Error.invalidBody name)
  return ⟨name, code⟩

def compare (pair : Pair) (left right : Inventory) : Except Error Bool := do
  if pair.language != "go" && pair.language != "typescript" then throw (.unsupportedLanguage pair.language)
  if pair.left == pair.right then throw (.sameCallable pair.left)
  let leftCode ← fragment left pair pair.left
  let rightCode ← fragment right pair pair.right
  if ¬ (left.end_byte < right.start_byte ∨ right.end_byte < left.start_byte) then throw .overlappingBodies
  return decide (CWE.UseOfRedundantCode leftCode rightCode)

end CWE.RedundantCode.Source
