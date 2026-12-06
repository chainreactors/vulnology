import Vulnology.CWE.ComponentTrustReview

namespace VulnologyTests.Proofs.ComponentTrustReview

theorem case_1357_required_rating_completions : (
open CWE.ComponentTrust in ∀ r : Review, r.test = true ↔ r.meaning
) :=
CWE.ComponentTrust.Review.correct

theorem case_1357_reviewed_negative_excludes_all_completions : (
open CWE CWE.ComponentTrust in ∀ {r : Review}, r.check = .ok r → r.test = false → ∀ sufficient, r.agrees sufficient → ¬ RelianceOnInsufficientlyTrustworthyComponent (r.model sufficient) true
) :=
@CWE.ComponentTrust.Review.checked_negative

end VulnologyTests.Proofs.ComponentTrustReview
