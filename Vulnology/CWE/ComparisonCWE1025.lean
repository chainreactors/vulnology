import Vulnology.CWE.Comparison
import Vulnology.CWE.ComparisonCWE1023

/-! CWE-1025, Class. An actual comparison uses a factor outside the approved
set of characteristics. Permitted is independent of required: an optional
legitimate factor is not wrong merely because it is not mandatory. Examined
means an actual input to the comparison, not an unrelated log or field read. -/
namespace CWE

abbrev ComparisonUsingWrongFactors
    (m : FactorComparison Occurrence Entity Result Factor) (occurrence : Occurrence) : Prop :=
  (∃ result, m.comparison.Performed occurrence result) ∧
    ∃ factor, m.examined occurrence factor ∧ ¬ m.permitted occurrence factor

theorem permittedFactors_exclude_wrongComparisonFactors
    {m : FactorComparison Occurrence Entity Result Factor} {occurrence}
    (permitted : ∀ factor, m.examined occurrence factor → m.permitted occurrence factor) :
    ¬ ComparisonUsingWrongFactors m occurrence := by
  rintro ⟨_, factor, examined, wrong⟩
  exact wrong (permitted factor examined)

theorem wrongFactors_with_contract_implies_incorrectComparison
    {m : FactorComparison Occurrence Entity Result Factor} {occurrence}
    (relevant : m.comparison.securityRelevant occurrence)
    (contract : ∀ result, m.comparison.Performed occurrence result →
      m.comparison.correct occurrence (m.comparison.left occurrence) (m.comparison.right occurrence) result →
      ∀ factor, m.examined occurrence factor → m.permitted occurrence factor)
    (wrong : ComparisonUsingWrongFactors m occurrence) : IncorrectComparison m.comparison occurrence := by
  rcases wrong with ⟨⟨result, performed⟩, factor, examined, forbidden⟩
  exact ⟨relevant, result, performed, fun correct => forbidden (contract result performed correct factor examined)⟩

end CWE
