import Vulnology.CWE.ObjectComparisonOperation
import Vulnology.CWE.ObjectComparison

/-! CWE-595, Variant. Actual reference comparison substitutes for required
contents comparison and misses an actually equivalent pair. Intended identity
comparison and successful recognition of an interned pair are separate cases. -/
namespace CWE

abbrev ComparisonOfReferencesInsteadOfContents
    (m : ObjectComparison Occurrence Entity Operator Result) (occurrence : Occurrence) : Prop :=
  m.contentsRequired occurrence ∧
    m.equivalentContents occurrence (m.operation.comparison.left occurrence) (m.operation.comparison.right occurrence) ∧
    ∃ operator result, m.operation.Applied occurrence operator result ∧
      m.referenceOperator occurrence operator ∧ ¬ m.detectsEquivalent occurrence result

theorem nonReferenceOperators_exclude_referenceInsteadOfContents
    {m : ObjectComparison Occurrence Entity Operator Result} {occurrence}
    (notReferences : ∀ operator result, m.operation.Applied occurrence operator result →
      ¬ m.referenceOperator occurrence operator) : ¬ ComparisonOfReferencesInsteadOfContents m occurrence := by
  rintro ⟨_, _, operator, result, applied, references, _⟩
  exact notReferences operator result applied references

theorem detectedEquivalence_excludes_referenceInsteadOfContents
    {m : ObjectComparison Occurrence Entity Operator Result} {occurrence}
    (detects : ∀ operator result, m.operation.Applied occurrence operator result →
      m.detectsEquivalent occurrence result) : ¬ ComparisonOfReferencesInsteadOfContents m occurrence := by
  rintro ⟨_, _, operator, result, applied, _, missed⟩
  exact missed (detects operator result applied)

end CWE
