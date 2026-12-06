import Vulnology.CWE.EditionSubmissionObservation
import Vulnology.CWE.ImmutableWebParameter
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SubmittedParameter
open EditionSubmission

inductive Facet where | admission | cookieUse
inductive Use where | admission | cookieUse (critical : Bool)

structure Evidence extends Observation where
  web : Bool
  external : Bool
  use : Use

def Evidence.parameter (e : Evidence) : WebParameter Unit String :=
  ⟨e.element,e.web = true,e.external = true,fun _ => e.offered,fun _ => e.admitted⟩

def Evidence.meaning (e : Evidence) : Prop :=
  match e.use with
  | .admission => ExternalControlOfAssumedImmutableWebParameter e.parameter
  | .cookieUse critical => e.parameter.cookieReliance (e.cookie = true) (critical = true)
      (fun _ => some e.baseline) (fun _ => some e.effective)

instance (e : Evidence) : Decidable e.meaning := by
  unfold Evidence.meaning
  cases e.use with
  | admission =>
    cases offered : e.offered with
    | none => exact isFalse (by simp [ExternalControlOfAssumedImmutableWebParameter, AssumedConstant.changed,
        Evidence.parameter, Observation.element, offered])
    | some v =>
      apply decidable_of_iff (e.web = true ∧ e.external = true ∧ e.fixed = true ∧ e.feasible = true ∧
        e.admitted = some v ∧ v ≠ e.issued)
      simp [ExternalControlOfAssumedImmutableWebParameter, AssumedConstant.changed,
        Evidence.parameter, Observation.element, offered, and_assoc]
  | cookieUse critical =>
    cases offered : e.offered with
    | none => exact isFalse (by simp [WebParameter.cookieReliance, AssumedConstant.changed,
        Evidence.parameter, Observation.element, offered])
    | some v =>
      apply decidable_of_iff (e.web = true ∧ e.external = true ∧ e.cookie = true ∧ critical = true ∧
        e.fixed = true ∧ e.feasible = true ∧ e.admitted = some v ∧ e.baseline = e.issued ∧ e.effective = v ∧ v ≠ e.issued)
      simp [WebParameter.cookieReliance, AssumedConstant.changed, Evidence.parameter, Observation.element,
        offered, and_assoc]

def rule (facet : Facet) : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a
    let use ← match facet with
      | .admission => pure Use.admission
      | .cookieUse => Use.cookieUse <$> required "publicationCritical" a.publicationCritical
    return ⟨o, ← required "web" a.web, ← required "external" a.external,use⟩
  meaning := Evidence.meaning
  decideMeaning _ := inferInstance

end CWE.SubmittedParameter
