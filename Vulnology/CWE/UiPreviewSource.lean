import Vulnology.Theories.Material
import Vulnology.CWE.UiInteraction
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.UI.Preview

structure TextNode where
  id : String
  text : String
  deriving Lean.FromJson

structure Label extends TextNode where
  input : String
  deriving Lean.FromJson

structure Snapshot where
  mask : Nat
  visible : List String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  browser : String
  control : String
  title : String
  inputs : List String
  labels : List Label
  paragraphs : List TextNode
  before : Snapshot
  after : Snapshot
  states : List (List String)
  deriving Lean.FromJson

/-- Each reviewed feature concerns hiding one particular preview field. The
request allows that field to disappear without other changes to preview fields. -/
structure Feature where
  control : String
  label : String
  target : String
  security : Bool
  obsolete : Bool
  appearsSupported : Bool
  supportReceipts : List String
  warnings : List String
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  fields : List String
  reviewedText : List String
  features : List Feature
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingBrowser | missingApproval | differentRelease | differentControl
  | missingFeature | ambiguousFeature | missingLabel | ambiguousLabel | invalidLayout
  | incompleteStates | differentClick | invalidVisibility | unknownText | invalidPolicy | hiddenInitially
  deriving DecidableEq

/-- The source, release, replay, selected control and security target scope the
causal premise even when two controls have identical effects and feedback. -/
structure Occurrence where
  html : String
  release : String
  replay : String
  control : String
  target : String

abbrev Evidence := Interaction Occurrence (List (String × Bool))

private def validateStates (r : Report) (label : Label) : Except Error Unit := do
  let ids := r.paragraphs.map (·.id)
  let allIds := r.inputs ++ r.labels.map (·.id) ++ ids
  if allIds.length > 64 || !allIds.Nodup || allIds.any String.isEmpty ||
      r.inputs.isEmpty || r.inputs.length > 6 || !(r.labels.all (fun l => r.inputs.contains l.input)) then
    throw .invalidLayout
  if r.states.length != 2 ^ r.inputs.length then throw .incompleteStates
  if !(r.states.all fun state => state.Nodup && state.all ids.contains) then throw .invalidVisibility
  let input ← CheckedInput.require .invalidLayout (r.inputs.idxOf? label.input)
  if r.before.mask != 0 || r.after.mask != 2 ^ input ||
      r.states[r.before.mask]? != some r.before.visible || r.states[r.after.mask]? != some r.after.visible then
    throw .differentClick

def inspect (r : Report) (html sr rr control : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-html-preview/1" then throw .wrongFormat
  if r.browser.isEmpty then throw .missingBrowser
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.sourceRevision != sr then throw .differentRelease
  if r.control != control then throw .differentControl
  let f ← CheckedInput.lookupUnique .missingFeature .ambiguousFeature control (a.features.map fun v => (v.control, v))
  let label ← CheckedInput.lookupUnique .missingLabel .ambiguousLabel control (r.labels.map fun v => (v.id, v))
  validateStates r label
  let fixedText := r.title :: r.labels.map (·.text)
  let texts := fixedText ++ r.paragraphs.map (·.text)
  if !(texts.all a.reviewedText.contains) || !(a.reviewedText.all texts.contains) then throw .unknownText
  if label.text != f.label || !a.fields.Nodup || !(a.fields.all (r.paragraphs.map (·.id)).contains) ||
      !a.fields.contains f.target || !((f.warnings ++ f.supportReceipts).all a.reviewedText.contains) then
    throw .invalidPolicy
  let before := r.before.visible
  let after := r.after.visible
  if !before.contains f.target then throw .hiddenInitially
  let delta := (a.fields.filter fun field => before.contains field != after.contains field).map
    fun field => (field, after.contains field)
  let newReceipt := r.paragraphs.any fun p =>
    !before.contains p.id && after.contains p.id && f.supportReceipts.contains p.text
  let warned := fixedText.any f.warnings.contains || r.paragraphs.any fun p =>
    (before.contains p.id || after.contains p.id) && f.warnings.contains p.text
  return {
    occurrence := ⟨html, sr, rr, control, f.target⟩
    requested := [(f.target, false)], alternatives := [], performed := if delta.isEmpty then none else some delta
    security := f.security, appearsSupported := f.appearsSupported, suggestsSupport := newReceipt
    implemented := r.states.any fun state => !state.contains f.target
    obsolete := f.obsolete, warned, configured := !after.contains f.target }

inductive Rule where | configuration | support | obsolescence | action

def Rule.meaning (q : Rule) (e : Evidence) : Prop := match q with
  | .configuration => ∀ cause, UIDiscrepancyForSecurityFeature e cause ↔ cause e.occurrence
  | .support => UnimplementedFeatureInUI e
  | .obsolescence => ObsoleteFeatureInUI e
  | .action => UIPerformsWrongAction e

instance (q : Rule) (e : Evidence) : Decidable (q.meaning e) := by
  cases q <;> unfold Rule.meaning
  · exact decidable_of_iff (Misconfigured e) (ui_causal_condition_iff e).symm
  all_goals infer_instance

def assess (q : Rule) (r html sr rr control a) := (inspect r html sr rr control a).map fun e => decide (q.meaning e)

theorem positive_iff (q r html sr rr control a) : assess q r html sr rr control a = .ok true ↔
    ∃ e, inspect r html sr rr control a = .ok e ∧ q.meaning e :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (q r html sr rr control a) : assess q r html sr rr control a = .ok false ↔
    ∃ e, inspect r html sr rr control a = .ok e ∧ ¬ q.meaning e :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (q r html sr rr control a reason) : assess q r html sr rr control a = .error reason ↔
    inspect r html sr rr control a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.UI.Preview
