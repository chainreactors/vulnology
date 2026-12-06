import Vulnology.Theories.Material
import Vulnology.CWE.CallableDocumentationSource
import Vulnology.CWE.CWE1085CommentedOutCodeVolume
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteCursor

namespace CWE.CommentedOutCode.Source

open CallableSource (File Comment CommentSpan horizontal supported)

structure Policy where
  format : String
  language : String
  callable : String
  max_lines : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  body : CommentSpan
  comments : List CommentSpan
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | wrongScope (language callable : String)
  | wrongRevision (found : String)
  | invalidBody (start stop : Nat)
  | outsideBody (site : Nat)
  | invalidDisabledCode (site line : Nat)
  | comments (error : Conventions.CommentStyle.Source.Error)
  deriving DecidableEq

def Policy.approved (policy : Policy) (file : File) : Except Error (Standard String) := do
  if policy.format != "witness-commented-out-code-policy/1" then throw (.wrongFormat policy.format)
  if !supported file.language || policy.language != file.language || policy.callable != file.callable then
    throw (.wrongScope policy.language policy.callable)
  return ⟨policy.callable, policy.max_lines⟩

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def initial (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

private def admittedAssignment (input : List Char) : Bool :=
  let left := input.takeWhile (fun c => initial c || digit c)
  match left, (input.drop left.length).dropWhile horizontal with
  | lead :: _, '=' :: right =>
    let value := right.dropWhile horizontal
    let numeral := value.takeWhile digit
    let tail := (value.drop numeral.length).dropWhile horizontal
    initial lead && left.take 7 == "legacy_".toList && left.length > 7 && !numeral.isEmpty && (numeral == ['0'] || numeral.head? != some '0') &&
      (tail.isEmpty || (tail.head? == some ';' && (tail.drop 1).all horizontal))
  | _, _ => false

/-- The explicit tag distinguishes intentionally disabled code from prose and
examples. The known fragment still has to be a plain numeric assignment. -/
def disabledLines (comment : Comment) : Except Error (List (Nat × Nat)) := do
  let mut sites := []
  for (line, pos) in (CallableSource.annotationLines comment).zipIdx 1 do
    let tag := "@witness-disabled-code"
    if line.takeWhile (!horizontal ·) == tag.toList then
      if !admittedAssignment (line.drop tag.length |>.dropWhile horizontal) then
        throw (.invalidDisabledCode comment.site pos)
      sites := (comment.site, pos) :: sites
  return sites.reverse

private def ensureBody (span : CommentSpan) (text : String) : Except Error Unit := do
  let start := span.start_byte
  let stop := span.end_byte
  let failure := Error.invalidBody start stop
  if start == 0 || start > stop then throw failure
  let (_, opening) ← CheckedInput.require failure (SourceByteCursor.advance false text.toList (start - 1) [])
  if opening.head? != some '{' then throw failure
  let (_, closing) ← CheckedInput.require failure (SourceByteCursor.advance false opening (stop - start + 1) [])
  if closing.head? != some '}' then throw failure

def Report.measure (report : Report) (file : File) : Except Error (Inventory String Nat) := do
  if report.format != "witness-body-comments-source/1" then throw (.wrongFormat report.format)
  if !supported file.language || report.language != file.language || report.function != file.callable then
    throw (.wrongScope report.language report.function)
  if report.source_sha256 != file.revision then throw (.wrongRevision report.source_sha256)
  ensureBody report.body file.text
  for span in report.comments do
    if span.start_byte < report.body.start_byte || report.body.end_byte < span.end_byte then
      throw (.outsideBody span.start_byte)
  let comments ← (Conventions.CommentStyle.Source.bindComments report.comments file.text).mapError Error.comments
  let mut source := file.text.toList
  let mut offset := 0
  let mut line := 1
  let mut blocks := []
  for comment in comments do
    let failure := Error.outsideBody comment.site
    let (prior, tail) ← CheckedInput.require failure (SourceByteCursor.advance true source (comment.site - offset) [])
    line := line + prior.count '\n'
    let localLines ← disabledLines comment
    blocks := localLines.map (fun (_, within) => line + within - 1) :: blocks
    offset := comment.site
    source := tail
  return ⟨file.callable, blocks.reverse.flatten⟩

def review (policy : Policy) (report : Report) (file : File) : Except Error (Nat × Bool) := do
  let standard ← policy.approved file
  let measured ← report.measure file
  return (measured.volume, decide (CWE.InvokableWithExcessiveCommentedOutCode standard measured))

end CWE.CommentedOutCode.Source
