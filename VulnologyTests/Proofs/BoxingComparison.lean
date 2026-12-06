import Vulnology.CWE.BoxingComparison

namespace VulnologyTests.Proofs.BoxingComparison

theorem case_1235_closed_comparison : (
open CWE.Boxing in ∀ c : Comparison, c.test = true ↔ c.meaning
) :=
CWE.Boxing.Comparison.correct

end VulnologyTests.Proofs.BoxingComparison
