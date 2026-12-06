import Vulnology.CWE.EditionSubmissionObservation

namespace VulnologyTests.Proofs.EditionSubmissionObservation

theorem edition_published_change : (
open CWE in ∀ (o : EditionSubmission.Observation) (r : String), o.element.changed (fun _ v => some r = some v) ↔ o.fixed = true ∧ o.feasible = true ∧ r ≠ o.issued
) :=
CWE.EditionSubmission.Observation.published_change

end VulnologyTests.Proofs.EditionSubmissionObservation
