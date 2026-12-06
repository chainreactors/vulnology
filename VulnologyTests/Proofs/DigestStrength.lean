import Vulnology.CWE.DigestStrength

namespace VulnologyTests.Proofs.DigestStrength

theorem case_328_reviewed_upper_bound : (
open CWE in ∀ (e : DigestStrength.Evidence), e.test = true ↔ e.violation
) :=
CWE.DigestStrength.Evidence.correct

theorem case_328_compatible_models : (
open CWE in ∀ {U S R : Type} {e : DigestStrength.Evidence} {m : HashSecurity U S R} {u s}, (e.test = true ∨ e.excluded = true) → m.used u s → (∀ p, m.expected u p ↔ p ∈ e.expected) → (∀ v ∈ e.estimates, v.upper ≤ e.budget → m.Attainable u s v.property) → (∀ v ∈ e.estimates, e.budget < v.lower → ¬ m.Attainable u s v.property) → (e.violation ↔ UseOfWeakHash m u s)
) :=
by intro U S R e m u s d a exp upper lower; exact CWE.DigestStrength.Evidence.reflect d a exp upper lower

end VulnologyTests.Proofs.DigestStrength
