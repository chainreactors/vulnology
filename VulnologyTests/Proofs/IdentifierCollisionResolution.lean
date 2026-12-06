import Vulnology.CWE.IdentifierCollisionResolution

namespace VulnologyTests.Proofs.IdentifierCollisionResolution

theorem case_694_to_99_duplicate_selected_identifier_resolves_beyond_the_unique_intended_target : (
open CWE in ∀ {C W R K I : Type} (a : ResourceIdentifiers C W R K)
  (n : ResourceNaming C I K R) c i key, UseOfMultipleResourcesWithDuplicateIdentifier a c →
  (∀ other, a.requiresUnique c other → other = key) →
  n.reference.inScope c → n.received c i → n.identifier c i key → n.reference.supplied c key →
  ResourceNaming.failedRestriction n.inputRestriction (c,i) (n.reference.supplied c key) →
  (∃ r, n.reference.uses c key r) →
  (∀ w r, a.possible c w → a.used c w r → a.named c w r key → n.reference.resolves c key r) →
  (∀ a b, n.reference.intended c a → n.reference.intended c b → a = b) →
  ImproperControlOfResourceIdentifiers n c
) :=
open CWE in fun _ _ _ _ _ => ResourceIdentifiers.sharedIdentifier_implies_failedControl

end VulnologyTests.Proofs.IdentifierCollisionResolution
