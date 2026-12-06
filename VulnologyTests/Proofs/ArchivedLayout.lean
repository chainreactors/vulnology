import Vulnology.CWE.ArchivedLayout

namespace VulnologyTests.Proofs.ArchivedLayout

theorem archived_layout_assessment_equivalence : (
open CWE.ArchivedLayout in ∀ q : Rule, ∀ e : Evidence q, q.test e = true ↔ q.meaning e
) :=
CWE.ArchivedLayout.Rule.correct

end VulnologyTests.Proofs.ArchivedLayout
