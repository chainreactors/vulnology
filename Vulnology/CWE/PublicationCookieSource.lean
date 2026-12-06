import Vulnology.Theories.Material
import Vulnology.CWE.CookieOperation
import Vulnology.CWE.EditionPublication
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PublicationCookie
open EditionSubmission

structure Review extends EditionSubmission.Review where
  user : String
  settings : List (String × List (Option String × Bool))
  actualIsReference : Bool
  referenceFeasible : Option Bool
  deriving Lean.FromJson

inductive Error where
  | publication (reason : EditionSubmission.Error)
  | unknownUser | ambiguousUser | unknownSetting | ambiguousSetting
  deriving DecidableEq

structure Sample where
  setting : Option String
  writes : List String
  feasible : Bool

structure Evidence where
  user : String
  cookie : Bool
  critical : Bool
  actual : Sample
  comparison : Sample
  valid : Bool

def Evidence.model (e : Evidence) : CookieOperation String String Bool (List String) where
  user := e.user
  cookie := e.cookie = true
  critical := e.critical = true
  feasible b := (if b then e.comparison else e.actual).feasible = true
  setting b := (if b then e.comparison else e.actual).setting
  performed b := (if b then e.comparison else e.actual).writes ≠ []
  effect b := some (if b then e.comparison else e.actual).writes
  validFor u v := if u = e.user ∧ v = e.actual.setting then some e.valid else none

def Evidence.meaning (e : Evidence) : Prop := RelianceOnCookieWithoutUserValidation e.model false

theorem Evidence.verdict (e : Evidence) : e.meaning ↔ e.cookie = true ∧ e.critical = true ∧
    e.actual.writes ≠ [] ∧ e.valid = false ∧ e.actual.setting ≠ e.comparison.setting ∧
    e.actual.feasible = true ∧ e.comparison.feasible = true ∧ e.actual.writes ≠ e.comparison.writes := by
  simp [meaning, RelianceOnCookieWithoutUserValidation, CookieOperation.relies, EffectiveChoice.Changes,
    model, Bool.exists_bool, and_assoc]

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r source sr rr a := do
    let p ← (publication r source sr rr a.toReview).mapError Error.publication
    let field := fun name value => (required name value).mapError Error.publication
    let reference : Sample := ⟨some r.issued,p.reference.writes,← field "referenceFeasible" a.referenceFeasible⟩
    let submitted : Sample := ⟨p.offered,p.submitted.writes,← field "feasible" a.feasible⟩
    let (actual,comparison) := if a.actualIsReference then (reference,submitted) else (submitted,reference)
    let settings ← CheckedInput.lookupUnique .unknownUser .ambiguousUser a.user a.settings
    let valid ← CheckedInput.lookupUnique .unknownSetting .ambiguousSetting actual.setting settings
    return ⟨a.user,p.cookie,← field "publicationCritical" a.publicationCritical,actual,comparison,valid⟩
  meaning := Evidence.meaning
  decideMeaning e := decidable_of_iff _ e.verdict.symm

end CWE.PublicationCookie
