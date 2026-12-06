import Vulnology.CWE.ComparisonModel
import Vulnology.CWE.ObjectComparisonOperation

/-! A string comparison may conclude early after a genuine unequal position.
Otherwise the independently required byte/end positions must be examined.
Actual operator application and actual checks are independent of reporting.
No security relevance, incorrect-result or downstream-damage premise is added. -/
namespace CWE

structure PartialStringComparison (Occurrence : Type u) (Entity : Type v)
    (Operator : Type w) (Factor : Type x) where
  operation : AppliedComparison Occurrence Entity Operator Bool
  areStrings : Occurrence → Entity → Entity → Prop
  required : Occurrence → Factor → Prop
  examined : Occurrence → Factor → Prop
  decisiveMismatch : Occurrence → Prop

/-- Required coverage may be discharged by a real mismatch, which already
proves the complete entities unequal. Program limits never define required. -/
def PartialStringComparison.factors
    (m : PartialStringComparison Occurrence Entity Operator Factor) :
    FactorComparison Occurrence Entity Bool Factor where
  comparison := m.operation.comparison
  required := fun occurrence factor => m.required occurrence factor ∧ ¬ m.decisiveMismatch occurrence
  permitted := fun occurrence factor => m.required occurrence factor
  examined := m.examined

def PartialStringComparisonWeakness
    (m : PartialStringComparison Occurrence Entity Operator Factor) (occurrence : Occurrence) : Prop :=
  (∃ operator result, m.operation.Applied occurrence operator result) ∧
    m.areStrings occurrence (m.operation.comparison.left occurrence) (m.operation.comparison.right occurrence) ∧
    ¬ m.decisiveMismatch occurrence ∧
    ∃ factor, m.required occurrence factor ∧ ¬ m.examined occurrence factor

theorem complete_or_decisive_excludes_partialStringComparison
    {m : PartialStringComparison Occurrence Entity Operator Factor} {occurrence}
    (enough : m.decisiveMismatch occurrence ∨
      ∀ factor, m.required occurrence factor → m.examined occurrence factor) :
    ¬ PartialStringComparisonWeakness m occurrence := by
  rintro ⟨_, _, noMismatch, factor, required, missing⟩
  rcases enough with mismatch | complete
  · exact noMismatch mismatch
  · exact missing (complete factor required)

theorem partialStringComparison_implies_missingFactors
    {m : PartialStringComparison Occurrence Entity Operator Factor} {occurrence}
    (multiple : ∃ first second, first ≠ second ∧ m.required occurrence first ∧ m.required occurrence second)
    (partialComparison : PartialStringComparisonWeakness m occurrence) :
    ComparisonWithMissingFactors m.factors occurrence := by
  rcases partialComparison with ⟨⟨operator, result, applied⟩, _, noMismatch, factor, required, missing⟩
  rcases multiple with ⟨first, second, distinct, firstRequired, secondRequired⟩
  exact ⟨⟨result, applied.1⟩, ⟨first, second, distinct, ⟨firstRequired, noMismatch⟩,
    ⟨secondRequired, noMismatch⟩⟩, factor, ⟨required, noMismatch⟩, missing⟩

end CWE
