import Vulnology.Theories.Material
import Vulnology.CWE.CommentInformation
import Vulnology.CWE.SourceCommentSpans
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.CommentContent

open Conventions.CommentStyle (Comment)
open Conventions.CommentStyle.Source (Report File)

structure Item where
  span : SourceByteSpan
  sensitive : Bool
  deriving Lean.FromJson, DecidableEq

structure Evidence where
  bodies : List SourceByteSpan
  reviewed : List Item

def Evidence.model (e : Evidence) : CommentInformation Unit Unit SourceByteSpan Item where
  content := ⟨fun _ => True, fun _ _ => True, fun _ i => i ∈ e.reviewed, fun i => i.sensitive = true⟩
  source _ := True
  commentOf _ c := c ∈ e.bodies
  conveys c i := c.containsSpan i.span = true

def Evidence.meaning (e : Evidence) := InclusionOfSensitiveInformationInSourceCodeComments e.model ()

def Evidence.test (e : Evidence) : Bool :=
  e.bodies.any fun body => e.reviewed.any fun item => item.sensitive && body.containsSpan item.span

theorem Evidence.correct (e : Evidence) : e.test = true ↔ e.meaning := by
  simp only [test, List.any_eq_true, Bool.and_eq_true, meaning, InclusionOfSensitiveInformationInSourceCodeComments,
    model, InformationContent.SensitiveAt, exists_const, true_and, and_true]
  constructor
  · rintro ⟨body, member, item, checked, marked, inside⟩
    exact ⟨body, item, ⟨checked, marked⟩, member, inside⟩
  · rintro ⟨body, item, ⟨checked, marked⟩, member, inside⟩
    exact ⟨body, member, item, checked, marked, inside⟩

/-- Reviewed bytes must lie wholly inside a lexical body. Delimiter spelling
can be present in a string or regular expression without introducing a comment. -/
def bodySpan (c : Comment) : SourceByteSpan :=
  let start := c.site + (match c.form with | .line | .block => 2 | .docBlock => 3)
  ⟨start, start + (String.mk c.body).utf8ByteSize⟩

structure Approval where
  sourceRevision : String
  reportRevision : String
  file : String
  language : String
  items : List Item
  deriving Lean.FromJson

inductive Error where
  | missingReview | wrongFile | differentSource | differentReplay | duplicateItem | invalidItem (start stop : Nat)
  | comments (error : Conventions.CommentStyle.Source.Error)
  deriving DecidableEq

def inspect (r : Report) (source sr rr file : String) (approval : Option Approval) : Except Error Evidence := do
  let a ← CheckedInput.require .missingReview approval
  if a.file.isEmpty || a.file != file then throw .wrongFile
  if a.sourceRevision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReplay
  let inventory ← (r.bind ⟨file, a.language, sr, source⟩).mapError Error.comments
  if !(a.items.map (·.span)).Nodup then throw .duplicateItem
  for item in a.items do
    let s := item.span
    if s.start_byte ≥ s.end_byte || (s.read source).isNone then throw (.invalidItem s.start_byte s.end_byte)
  return ⟨inventory.comments.map bodySpan, a.items⟩

def assess (r source sr rr file a) := (inspect r source sr rr file a).map Evidence.test

theorem positive_iff (r source sr rr file a) : assess r source sr rr file a = .ok true ↔
    ∃ e, inspect r source sr rr file a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r source sr rr file a) : assess r source sr rr file a = .ok false ↔
    ∃ e, inspect r source sr rr file a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r source sr rr file a reason) : assess r source sr rr file a = .error reason ↔
    inspect r source sr rr file a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.CommentContent
