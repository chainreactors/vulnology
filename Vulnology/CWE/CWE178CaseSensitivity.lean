import Vulnology.CWE.Comparison
import Vulnology.CWE.CaseSensitiveResourceUse

/-! CWE-178: an actual mismatch with the resource's case policy produces an
inconsistent access/property result. The same continuation with the approved
case result is correct. Always lowercasing is not assumed correct: a target
may intentionally distinguish case variants. No security-use premise. -/
namespace CWE

def ImproperHandlingOfCaseSensitivity
    (m : CaseSensitiveResourceUse Occurrence Name Resource Behavior) (occurrence : Occurrence) : Prop :=
  ∃ result,
    m.comparison.Performed occurrence result ∧
    m.comparison.right occurrence = m.canonicalName (m.resource occurrence) ∧
    m.caseVariant (m.comparison.left occurrence) (m.comparison.right occurrence) ∧
    result ≠ m.targetEquivalent (m.resource occurrence)
      (m.comparison.left occurrence) (m.comparison.right occurrence) ∧
    m.actualUse occurrence (m.resource occurrence) (m.consume occurrence result) ∧
    ¬ m.correct occurrence (m.consume occurrence result) ∧
    m.correct occurrence (m.consume occurrence
      (m.targetEquivalent (m.resource occurrence) (m.comparison.left occurrence) (m.comparison.right occurrence)))

theorem targetCaseComparison_excludes_178
    {m : CaseSensitiveResourceUse Occurrence Name Resource Behavior} {occurrence}
    (policyMatches : ∀ result, m.comparison.Performed occurrence result →
      result = m.targetEquivalent (m.resource occurrence)
        (m.comparison.left occurrence) (m.comparison.right occurrence)) :
    ¬ ImproperHandlingOfCaseSensitivity m occurrence := by
  rintro ⟨result, actual, _, _, different, _⟩
  exact different (policyMatches result actual)

theorem correctCaseResourceUses_exclude_178
    {m : CaseSensitiveResourceUse Occurrence Name Resource Behavior} {occurrence}
    (correct : ∀ result, m.comparison.Performed occurrence result →
      m.actualUse occurrence (m.resource occurrence) (m.consume occurrence result) →
      m.correct occurrence (m.consume occurrence result)) :
    ¬ ImproperHandlingOfCaseSensitivity m occurrence := by
  rintro ⟨result, actual, _, _, _, used, wrong, _⟩
  exact wrong (correct result actual used)

end CWE
