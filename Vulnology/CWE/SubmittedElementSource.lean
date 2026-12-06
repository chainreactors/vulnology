import Vulnology.CWE.EditionSubmissionObservation
import Vulnology.CWE.AssumedImmutableData
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SubmittedElement
open EditionSubmission

structure Evidence extends Observation where
  untrusted : Bool

def Evidence.meaning (e : Evidence) : Prop :=
  ModificationOfAssumedImmutableData e.element (e.untrusted = true) (fun _ => some e.effective)

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a
    return ⟨o, ← required "untrusted" a.untrusted⟩
  meaning := Evidence.meaning
  decideMeaning e := decidable_of_iff
    (e.untrusted = true ∧ e.fixed = true ∧ e.feasible = true ∧ e.effective ≠ e.issued)
    (and_congr_right fun _ => (e.toObservation.published_change e.effective).symm)

end CWE.SubmittedElement
