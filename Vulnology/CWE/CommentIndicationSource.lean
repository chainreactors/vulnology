import Vulnology.Theories.Material
import Vulnology.CWE.CommentIndication
import Vulnology.CWE.SourceCommentSpans
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CommentIndication.Source

open Conventions.CommentStyle (Comment)
open Conventions.CommentStyle.Source (Report)

structure Reading where
  site : Nat
  body : String
  ordinary : Bool
  kind : Option Kind
  subject : Option String
  assertion : Option String
  deriving Lean.FromJson

structure Review where
  language : String
  sourceRevision : String
  reportRevision : String
  readings : List Reading
  deriving Lean.FromJson

inductive Error where
  | differentSource | differentReport | differentInventory | differentBody | missingInterpretation | invalidInterpretation
  | comments (why : Conventions.CommentStyle.Source.Error)
  deriving DecidableEq

/-- Match the complete comment body, with its spelling and lexical site. The
independent review supplies the meaning in context. For an indication it
also identifies the subject and the assertion made about that subject. -/
private def classify (pair : Comment × Reading) : Except Error (Nat × Option Kind) := do
  let (c,a) := pair
  let body := String.mk (((c.body.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)
  if c.site != a.site then throw .differentInventory
  if body != a.body then throw .differentBody
  match a.ordinary, a.kind, a.subject, a.assertion with
  | true, none, none, none => return (c.site,none)
  | false, some k, some subject, some assertion =>
    if subject.toList.all Char.isWhitespace || assertion.toList.all Char.isWhitespace || body != subject ++ " " ++ assertion then
      throw .invalidInterpretation
    return (c.site,some k)
  | false, none, _, _ => throw .missingInterpretation
  | _, _, _, _ => throw .invalidInterpretation

private def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error (Assessment Nat) := do
  if !SourceDigest.isSha256 sr || a.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  let inventory ← (r.bind ⟨sr,a.language,sr,src⟩).mapError Error.comments
  if a.readings.length != inventory.comments.length then throw .differentInventory
  return ⟨← (inventory.comments.zip a.readings).mapM classify⟩

def rule : SourceInspection.Rule Report Review Error (Assessment Nat) where
  inspect := inspect
  meaning := SuspiciousComment
  decideMeaning _ := inferInstance

end CWE.CommentIndication.Source
