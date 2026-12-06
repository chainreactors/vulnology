import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.ComparisonModel

theorem case_1023_to_697_refinement : (
open CWE in ∀ {Occurrence : Type} {Entity : Type}
  {Result : Type} {Factor : Type} {m : FactorComparison Occurrence Entity Result Factor}
  {occurrence : Occurrence},
  m.comparison.securityRelevant occurrence →
    (∀ (result : Result),
        m.comparison.Performed occurrence result →
          m.comparison.correct occurrence (m.comparison.left occurrence) (m.comparison.right occurrence) result →
            ∀ (factor : Factor), m.required occurrence factor → m.examined occurrence factor) →
      ComparisonWithMissingFactors m occurrence → IncorrectComparison m.comparison occurrence
) :=
@CWE.missingFactors_with_contract_implies_incorrectComparison

theorem case_1025_to_697_refinement : (
open CWE in ∀ {Occurrence : Type} {Entity : Type}
  {Result : Type} {Factor : Type} {m : FactorComparison Occurrence Entity Result Factor}
  {occurrence : Occurrence},
  m.comparison.securityRelevant occurrence →
    (∀ (result : Result),
        m.comparison.Performed occurrence result →
          m.comparison.correct occurrence (m.comparison.left occurrence) (m.comparison.right occurrence) result →
            ∀ (factor : Factor), m.examined occurrence factor → m.permitted occurrence factor) →
      ComparisonUsingWrongFactors m occurrence → IncorrectComparison m.comparison occurrence
) :=
@CWE.wrongFactors_with_contract_implies_incorrectComparison

end VulnologyTests.Proofs.ComparisonModel
