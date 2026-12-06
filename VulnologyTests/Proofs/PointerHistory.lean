import Vulnology.Mod.PointerHistory

namespace VulnologyTests.Proofs.PointerHistory

theorem case_825_lifetime_parent : (
open CWE in ∀ {R T P : Type} {p : PointerValidity R T P} {ptr now}, ExpiredPointerDereference p ptr now →
   (p.dereferences ptr now → p.history.operates (p.target ptr) now) →
   (¬ p.valid ptr now → ∃ t, p.history.before t now ∧ p.history.Invalidated (p.target ptr) t) →
   OperationAfterRelease p.history (p.target ptr) now
) :=
CWE.expiredPointer_with_invalidation_binding_implies_operationAfterRelease

end VulnologyTests.Proofs.PointerHistory
