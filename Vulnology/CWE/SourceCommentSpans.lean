import Vulnology.Theories.Material
import Vulnology.CWE.CommentInventory
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteCursor

namespace CWE.Conventions.CommentStyle
namespace Source

structure Span where
  start_byte : Nat
  end_byte : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  comments : List Span
  deriving Lean.FromJson

structure File where
  scope : String
  language : String
  revision : String
  source : String

inductive Error where
  | wrongFormat (format : String)
  | wrongScope (scope : String)
  | wrongLanguage (language : String)
  | wrongRevision (revision : String)
  | invalidPolicy
  | unknownForm (form : String)
  | tooManyComments (count : Nat)
  | invalidSpan (start stop : Nat)
  | invalidComment (site : Nat)
  deriving DecidableEq

def allowedLanguage (language : String) : Bool := language == "go" || language == "typescript"

private def blockBody (body : List Char) (taken : List Char) : Option (List Char) :=
  match body with
  | ['*', '/'] => some taken.reverse
  | '*' :: '/' :: _ | [] => none
  | first :: rest => blockBody rest (first :: taken)

private def parseComment (site : Nat) (text : List Char) : Except Error Comment := do
  match text with
  | '/' :: '/' :: rest =>
      if rest.any (fun c => c == '\r' || c == '\n' || c == '\u2028' || c == '\u2029') then
        throw (.invalidComment site)
      return ⟨site, .line, rest⟩
  | '/' :: '*' :: rest =>
      let body ← CheckedInput.require (.invalidComment site) (blockBody rest [])
      match body with
      | '*' :: tail => return ⟨site, .docBlock, tail⟩
      | _ => return ⟨site, .block, body⟩
  | _ => throw (.invalidComment site)

def Span.resolve (span : Span) (tail : List Char) (prior : Nat) : Except Error (Comment × List Char) := do
  let start := span.start_byte
  let stop := span.end_byte
  if start < prior || start >= stop then throw (.invalidSpan start stop)
  let invalid := Error.invalidSpan start stop
  let (_, suffix) ← CheckedInput.require invalid (SourceByteCursor.advance false tail (start - prior) [])
  let (text, remaining) ← CheckedInput.require invalid (SourceByteCursor.advance true suffix (stop - start) [])
  return (← parseComment start text, remaining)

/-- Validate parser-selected comment spans against the complete original text. -/
def bindComments (spans : List Span) (source : String) : Except Error (List Comment) := do
  if spans.length > 256 then throw (.tooManyComments spans.length)
  let (_, _, comments) ← spans.foldlM (fun (prior, tail, seen) span => do
    let (comment, remaining) ← span.resolve tail prior
    return (span.end_byte, remaining, comment :: seen)) (0, source.toList, [])
  return comments.reverse

def Report.bind (report : Report) (file : File) : Except Error Inventory := do
  if report.format != "witness-comment-spans-source/1" then throw (.wrongFormat report.format)
  if !allowedLanguage file.language || report.language != file.language then throw (.wrongLanguage report.language)
  if report.source_sha256 != file.revision then throw (.wrongRevision report.source_sha256)
  return ⟨file.scope, file.language, ← bindComments report.comments file.source⟩

end Source
end CWE.Conventions.CommentStyle
