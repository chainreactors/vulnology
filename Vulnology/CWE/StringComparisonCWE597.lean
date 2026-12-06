import Vulnology.CWE.ObjectComparisonOperation
import Vulnology.CWE.StringComparison

/-! CWE-597, Variant. The operator violates the host-approved string-comparison
contract. Spelling and coincidental truth-value agreement do not decide this;
reference semantics or an already missed equivalent pair are not required. -/
namespace CWE

abbrev WrongOperatorInStringComparison
    (m : StringComparison Occurrence Entity Operator Result) (occurrence : Occurrence) : Prop :=
  m.areStrings occurrence (m.operation.comparison.left occurrence) (m.operation.comparison.right occurrence) ∧
    ∃ operator result, m.operation.Applied occurrence operator result ∧ ¬ m.approvedOperator occurrence operator

theorem approvedOperators_exclude_wrongStringOperator
    {m : StringComparison Occurrence Entity Operator Result} {occurrence}
    (approved : ∀ operator result, m.operation.Applied occurrence operator result →
      m.approvedOperator occurrence operator) : ¬ WrongOperatorInStringComparison m occurrence := by
  rintro ⟨_, operator, result, applied, wrong⟩
  exact wrong (approved operator result applied)

end CWE
