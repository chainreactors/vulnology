import Vulnology.CWE.ResourceReleaseRules

namespace VulnologyTests.Proofs.ResourceReleaseRules

theorem case_772_improper_release : (
∀ {R T : Type} {r : CWE.ResourceRelease R T} {resource : R} {observed : T}, CWE.MissingResourceRelease r resource observed → CWE.ImproperResourceRelease r resource observed
) :=
@CWE.missingResourceRelease_implies_improperResourceRelease

theorem case_404_cleanup_on_expiration_or_revocation : (
open CWE in ∀ {R M : Type} {p : ResourceRelease R M} {r : R} {t : M}, p.history.inScope r t → (p.history.expired r t ∨ p.history.revoked r t) → (p.history.expired r t → p.releaseDue r t) → (p.history.revoked r t → p.releaseDue r t) → (ImproperResourceRelease p r t ↔ ¬ ∃ u, p.history.AtOrBefore u t ∧ p.history.released r u ∧ p.correctRelease r u)
) :=
open CWE in fun scope reason expires revokes => ⟨fun failure => failure.2.2, fun missing => ⟨scope, reason.elim expires revokes, missing⟩⟩

end VulnologyTests.Proofs.ResourceReleaseRules
