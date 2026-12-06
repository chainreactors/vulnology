import Vulnology.Theories.Material
import Vulnology.Theories.SourceTextFields
import Vulnology.CWE.SourceCommentSpans

namespace CWE.CallableSource

abbrev CommentSpan := Conventions.CommentStyle.Source.Span
abbrev Comment := Conventions.CommentStyle.Comment

structure File where
  language : String
  revision : String
  callable : String
  text : String

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  comments : List CommentSpan
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | wrongScope (language callable : String)
  | wrongRevision (found : String)
  | comments (error : Conventions.CommentStyle.Source.Error)
  deriving DecidableEq

abbrev supported := Conventions.CommentStyle.Source.allowedLanguage

def Report.bind (report : Report) (file : File) : Except Error (List Comment) := do
  if report.format != "witness-callable-documentation-source/1" then throw (.wrongFormat report.format)
  if !supported file.language || report.language != file.language || report.function != file.callable then
    throw (.wrongScope report.language report.function)
  if report.source_sha256 != file.revision then throw (.wrongRevision report.source_sha256)
  (Conventions.CommentStyle.Source.bindComments report.comments file.text).mapError Error.comments

def horizontal (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

def annotationLines (comment : Comment) : List (List Char) :=
  (SourceTextFields.split (· == '\n') comment.body).map (·.dropWhile (fun c => horizontal c || c == '*'))

def annotationWords (line : List Char) : List (List Char) :=
  (SourceTextFields.split horizontal line).filter (fun word => !word.isEmpty)

end CWE.CallableSource
