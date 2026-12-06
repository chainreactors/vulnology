import Vulnology.Theories.Material
import Vulnology.CWE.HomoglyphDisplay
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.ScienceSymbols

structure Label where
  id : String
  code : Nat
  qualifier : String
  font : String
  png : String
  deriving Lean.FromJson

structure Row where
  glyph : Nat
  middle : Nat
  endInk : Nat
  deriving Lean.FromJson, BEq

structure Paint where
  id : String
  png : String
  rows : List Row
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  paint_sha256 : String
  browser : String
  control : String
  bodySite : Nat
  panels : List Label
  deriving Lean.FromJson

structure Identity where
  id : String
  meaning : String
  deriving Lean.FromJson

/-- Thresholds and the confusion judgment refer only to this reader, task, pair
and display. Changed raster rows alone are not a universal psychophysical scale. -/
structure Review where
  sourceRevision : String
  reportRevision : String
  paintRevision : String
  reader : String
  task : String
  actual : Identity
  reference : Identity
  similarRows : Option Nat
  distinguishableAboveRows : Option Nat
  otherCuesSuffice : Option Bool
  misreadingPossible : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentPaint | unknownBrowser | invalidChart
  | wrongPair | invalidCapture | unknownContext | unknownSimilarity | unknownDistinction | unknownCues
  | unknownMisreading | invalidCriterion
  deriving DecidableEq

structure Evidence where
  actual : Nat
  reference : Nat
  actualMeaning : String
  referenceMeaning : String
  similar : Bool
  easilyDistinguished : Bool
  confusion : Bool

def Evidence.model (e : Evidence) : HomoglyphDisplay Unit Nat String where
  presented _ g := g = e.actual
  reference _ g := g = e.reference
  denotes _ g := if g = e.actual then e.actualMeaning else e.referenceMeaning
  resembles _ _ _ := e.similar = true
  distinguishesEasily _ _ _ := e.easilyDistinguished = true
  mayReadAs _ _ _ := e.confusion = true

abbrev Evidence.violation (e : Evidence) := InsufficientVisualDistinctionOfHomoglyphs e.model () e.actual e.reference

def Evidence.test (e : Evidence) := e.actual != e.reference && e.actualMeaning != e.referenceMeaning &&
  e.similar && !e.easilyDistinguished && e.confusion

theorem Evidence.correct (e : Evidence) : e.test = true ↔ e.violation := by
  by_cases same : e.reference = e.actual <;>
    simp [test, violation, InsufficientVisualDistinctionOfHomoglyphs, model, same, Ne.symm, and_assoc]

private def Label.source (l : Label) :=
  "<output id=\"" ++ l.id ++ "\"><span>&#" ++ toString l.code ++ ";</span><small>" ++ l.qualifier ++ "</small></output>\n"

private def Paint.valid (p : Paint) (l : Label) : Bool :=
  l.id == p.id && l.png == p.png && SourceDigest.isSha256 p.png && !l.font.isEmpty &&
    p.rows.length == 20 && p.rows.all (fun r => [r.glyph,r.middle,r.endInk].all (· < 16777216)) &&
    p.rows.any (fun r => r.glyph != 0) &&
    p.rows.any (fun r => r.middle != 0 || r.endInk != 0) == !l.qualifier.isEmpty

private def named (s : String) := !(s.toList.all Char.isWhitespace)

def inspect (r : Report) (source sr rr pr : String) (paint : List Paint) (approval : Review) : Except Error Evidence := do
  if r.format != "witness-science-symbols/1" then throw .wrongFormat
  if r.browser.isEmpty then throw .unknownBrowser
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || approval.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || approval.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 pr || r.paint_sha256 != pr || approval.paintRevision != pr then throw .differentPaint
  let [a,b] := r.panels | throw .invalidChart
  let [x,y] := paint | throw .invalidCapture
  let body := "<body>\n" ++ a.source ++ b.source ++ "</body></html>\n"
  if a.id.isEmpty || b.id.isEmpty || a.id == b.id ||
      (SourceByteSpan.mk r.bodySite source.utf8ByteSize).read source != some body then throw .invalidChart
  if !x.valid a || !y.valid b then throw .invalidCapture
  let (actual, reference) ← if r.control == a.id then pure (a,b) else if r.control == b.id then pure (b,a) else throw .wrongPair
  if approval.actual.id != actual.id || approval.reference.id != reference.id then throw .wrongPair
  if ![approval.reader, approval.task, approval.actual.meaning, approval.reference.meaning].all named then throw .unknownContext
  let similarity ← CheckedInput.require .unknownSimilarity approval.similarRows
  let distinction ← CheckedInput.require .unknownDistinction approval.distinguishableAboveRows
  let cues ← CheckedInput.require .unknownCues approval.otherCuesSuffice
  let possible ← CheckedInput.require .unknownMisreading approval.misreadingPossible
  if similarity > 20 || distinction > 20 then throw .invalidCriterion
  let rows := x.rows.zip y.rows
  let changedGlyph := rows.countP (fun (s,t) => s.glyph != t.glyph)
  let changedPanel := rows.countP (fun (s,t) => s != t)
  return ⟨actual.code, reference.code, approval.actual.meaning, approval.reference.meaning,
    decide (changedGlyph ≤ similarity), cues || decide (distinction < changedPanel), possible⟩

def assess (r source sr rr pr paint approval) := (inspect r source sr rr pr paint approval).map Evidence.test

theorem positive_iff (r source sr rr pr paint a) : assess r source sr rr pr paint a = .ok true ↔
    ∃ e, inspect r source sr rr pr paint a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r source sr rr pr paint a) : assess r source sr rr pr paint a = .ok false ↔
    ∃ e, inspect r source sr rr pr paint a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r source sr rr pr paint a why) : assess r source sr rr pr paint a = .error why ↔
    inspect r source sr rr pr paint a = .error why := CheckedAssessment.error_iff _ _ _

end CWE.ScienceSymbols
