import Vulnology.CWE.Comparison
import Vulnology.CWE.TypedComparison

/-! CWE-1024, Class, Incomplete. Actual comparison of distinct incompatible
types; neither a wrong observed value nor later security use is required. -/
namespace CWE

abbrev ComparisonOfIncompatibleTypes
    (m : TypedComparison Occurrence Entity Result TypeTag) (occurrence : Occurrence) : Prop :=
  (∃ result, m.comparison.Performed occurrence result) ∧
    m.typeOf (m.comparison.left occurrence) ≠ m.typeOf (m.comparison.right occurrence) ∧
    ¬ m.compatible occurrence (m.typeOf (m.comparison.left occurrence))
      (m.typeOf (m.comparison.right occurrence))

theorem compatibleActualTypes_excludes_1024
    {m : TypedComparison Occurrence Entity Result TypeTag} {occurrence}
    (compatible : m.compatible occurrence (m.typeOf (m.comparison.left occurrence))
      (m.typeOf (m.comparison.right occurrence))) :
    ¬ ComparisonOfIncompatibleTypes m occurrence := by
  intro defect
  exact defect.2.2 compatible

theorem equalActualTypes_excludes_1024
    {m : TypedComparison Occurrence Entity Result TypeTag} {occurrence}
    (same : m.typeOf (m.comparison.left occurrence) = m.typeOf (m.comparison.right occurrence)) :
    ¬ ComparisonOfIncompatibleTypes m occurrence := by
  intro defect
  exact defect.2.1 same

end CWE
