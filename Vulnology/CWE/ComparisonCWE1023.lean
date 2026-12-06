import Vulnology.CWE.Comparison
import Vulnology.CWE.ComparisonCWE697

/-! CWE-1023, Class. An actual comparison omits a required factor from a
multi-factor specification. A wrong result and security relevance are not
added to this entry's description. Factors can identify either entity's
characteristics; their interpretation must remain bound to this occurrence. -/
namespace CWE

abbrev ComparisonWithMissingFactors
    (m : FactorComparison Occurrence Entity Result Factor) (occurrence : Occurrence) : Prop :=
  (∃ result, m.comparison.Performed occurrence result) ∧ m.MultipleRequired occurrence ∧
    ∃ factor, m.required occurrence factor ∧ ¬ m.examined occurrence factor

theorem allRequiredFactors_exclude_missingComparisonFactors
    {m : FactorComparison Occurrence Entity Result Factor} {occurrence}
    (complete : ∀ factor, m.required occurrence factor → m.examined occurrence factor) :
    ¬ ComparisonWithMissingFactors m occurrence := by
  rintro ⟨_, _, factor, required, absent⟩
  exact absent (complete factor required)

theorem missingFactors_with_contract_implies_incorrectComparison
    {m : FactorComparison Occurrence Entity Result Factor} {occurrence}
    (relevant : m.comparison.securityRelevant occurrence)
    (contract : ∀ result, m.comparison.Performed occurrence result →
      m.comparison.correct occurrence (m.comparison.left occurrence) (m.comparison.right occurrence) result →
      ∀ factor, m.required occurrence factor → m.examined occurrence factor)
    (missing : ComparisonWithMissingFactors m occurrence) : IncorrectComparison m.comparison occurrence := by
  rcases missing with ⟨⟨result, performed⟩, _, factor, required, absent⟩
  exact ⟨relevant, result, performed, fun correct => absent (contract result performed correct factor required)⟩

end CWE
