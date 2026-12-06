import Vulnology.CWE.TypedComparisonModel
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.TypedComparisonModel__ComparisonModel

theorem case_1024_to_697_requires_compatible_operands : (
open CWE in ∀ {O E R T : Type} (m : TypedComparison O E R T) site,
  m.comparison.securityRelevant site →
  (∀ result, m.comparison.correct site (m.comparison.left site) (m.comparison.right site) result →
    m.compatible site (m.typeOf (m.comparison.left site)) (m.typeOf (m.comparison.right site))) →
  ComparisonOfIncompatibleTypes m site → IncorrectComparison m.comparison site
) :=
fun m site relevant compatible ⟨⟨result, performed⟩, _, mismatch⟩ =>
  ⟨relevant, result, performed, fun correct => mismatch (compatible result correct)⟩

end VulnologyTests.Proofs.TypedComparisonModel__ComparisonModel
