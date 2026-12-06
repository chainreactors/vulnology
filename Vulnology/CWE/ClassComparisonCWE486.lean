import Vulnology.CWE.ObjectComparisonOperation
import Vulnology.CWE.ClassComparison

/-! CWE-486, Variant. Comparing classes by name is the defect. An already wrong
result, different identities or security relevance are not additional premises. -/
namespace CWE

abbrev ComparisonOfClassesByName
    (m : ClassComparison Occurrence Entity Operator Result) (occurrence : Occurrence) : Prop :=
  m.areClasses occurrence (m.operation.comparison.left occurrence) (m.operation.comparison.right occurrence) ∧
    ∃ operator result, m.operation.Applied occurrence operator result ∧ m.classNameOperator occurrence operator

theorem nonNameOperators_exclude_classNameComparison
    {m : ClassComparison Occurrence Entity Operator Result} {occurrence}
    (notNames : ∀ operator result, m.operation.Applied occurrence operator result →
      ¬ m.classNameOperator occurrence operator) : ¬ ComparisonOfClassesByName m occurrence := by
  rintro ⟨_, operator, result, applied, names⟩
  exact notNames operator result applied names

end CWE
