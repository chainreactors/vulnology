import Vulnology.Theories.Material
import Vulnology.CWE.CallableDocumentationSource
import Vulnology.CWE.CWE1116InaccurateSourceComments
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteCursor
import Vulnology.Theories.ConstantReturnSource

namespace CWE.SourceCommentAccuracy.Source

open ClaimObservation

open CallableSource (File Comment horizontal)
open ConstantReturnSource (quoted)

structure Report where
  format : String
  documentation : CallableSource.Report
  declaration : ConstantReturnSource.Span
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | documentation (error : CallableSource.Error)
  | nonAdjacentComment (site : Nat)
  | behavior (error : ConstantReturnSource.Error)
  | invalidAnnotation (site : Nat)
  deriving DecidableEq

private def whitespace (c : Char) : Bool := horizontal c || c == '\n'

private def ensureAttachment (report : Report) (file : File) (comments : List Comment) : Except Error Unit := do
  let mut prior := 0
  let mut source := file.text.toList
  let next := (report.documentation.comments.drop 1).map (·.start_byte) ++ [report.declaration.start_byte]
  for ((span, boundary), comment) in (report.documentation.comments.zip next).zip comments do
    let failure := Error.nonAdjacentComment span.start_byte
    if span.end_byte < prior || span.end_byte > boundary then throw failure
    let (_, gap) ← CheckedInput.require failure (SourceByteCursor.advance false source (span.end_byte - prior) [])
    let (text, tail) ← CheckedInput.require failure (SourceByteCursor.advance true gap (boundary - span.end_byte) [])
    let lines := text.count '\n'
    if !text.all whitespace || lines > 1 || (comment.form == .line && lines != 1) then throw failure
    prior := boundary
    source := tail

def claimsIn (callable : String) (comment : Comment) : Except Error (List (Claim String Unit String Nat)) := do
  let mut claims := []
  for line in CallableSource.annotationLines comment do
    let tag := "@witness-return"
    if line.takeWhile (!horizontal ·) == tag.toList then
      let failure := Error.invalidAnnotation comment.site
      let (value, trailing) ← CheckedInput.require failure (quoted (line.drop tag.length |>.dropWhile horizontal))
      if !trailing.all horizontal then throw failure
      claims := ⟨callable, (), value, comment.site⟩ :: claims
  return claims.reverse

def inspect (report : Report) (file : File) :
    Except Error (List (Claim String Unit String Nat) × Behavior String Unit String) := do
  if report.format != "witness-callable-declaration-source/1" then throw (.wrongFormat report.format)
  let comments ← (report.documentation.bind file).mapError Error.documentation
  ensureAttachment report file comments
  let value ← (ConstantReturnSource.read file.language file.callable file.text report.declaration).mapError Error.behavior
  let claims ← comments.mapM (claimsIn file.callable)
  return (claims.flatten, ⟨file.callable, fun () => some value⟩)

def review (report : Report) (file : File) : Except Error (List (Nat × Comparison)) := do
  let (claims, behavior) ← inspect report file
  return claims.map (fun claim => (claim.site, claim.compare behavior))

def verdict (report : Report) (file : File) : Except Error Bool := do
  let (claims, behavior) ← inspect report file
  return decide (CWE.InaccurateSourceCodeComment claims behavior)

end CWE.SourceCommentAccuracy.Source
