import Vulnology.CWE.CleanupRelease

namespace VulnologyTests.Proofs.CleanupRelease

theorem case_459_to_404_approved_release_suffices_for_required_cleanup : (
open CWE in ∀ {R T : Type} (c : SupportingResourceCleanup R T) (r : ResourceRelease R T) x t,
  IncompleteCleanup c x t → (c.inScope x t → r.history.inScope x t) →
  (c.cleanupDue x t → r.releaseDue x t) →
  (∀ s, r.history.AtOrBefore s t → r.history.released x s → r.correctRelease x s →
    c.completedAsRequired x t = some true) → ImproperResourceRelease r x t
) :=
open CWE in fun _ _ _ _ bad scope due completes => incompleteCleanup_implies_improperRelease bad scope due completes

end VulnologyTests.Proofs.CleanupRelease
