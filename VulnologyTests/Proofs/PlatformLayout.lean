import Vulnology.CWE.PlatformLayout

namespace VulnologyTests.Proofs.PlatformLayout

theorem platform_layout_bounded_observations : (
open CWE.PlatformLayout in ∀ q : Rule, ∀ e : Evidence q, q.test e = true ↔ q.meaning e
) :=
CWE.PlatformLayout.Rule.correct

end VulnologyTests.Proofs.PlatformLayout
