import Vulnology.CWE.IntegerEvaluation
import Vulnology.CWE.CWE191IntegerUnderflow

namespace CWE.IntegerSubtraction

/-- For every representable stored result, falling below the lower bound already
forces it to differ from the mathematical difference. The independent correctness
policy can still intentionally accept that result. -/
theorem underflow_iff (s : IntegerSubtraction Request) (request : Request) :
    IntegerUnderflow s request ↔
      s.integer.calculation.inScope request ∧
      s.integer.exact request < (s.integer.representation request).lower ∧
      ∃ value, s.integer.calculation.produced request (some value) ∧
        ¬ s.integer.calculation.correct request (some value) := by
  rw [s.exactSubtraction]
  constructor
  · rintro ⟨scope, below, v, produced, _, wrong⟩
    exact ⟨scope, below, v, produced, wrong⟩
  · rintro ⟨scope, below, v, produced, wrong⟩
    have lower := (s.integer.producedRepresentable request v produced).1
    have different : v ≠ s.integer.exact request := by rw [s.exactSubtraction]; omega
    exact ⟨scope, below, v, produced, different, wrong⟩

abbrev wrapping (range : IntegerRange) (left right : Int)
    (approved : Int → Option Int → Prop) (used : Bool) : IntegerSubtraction Unit where
  integer := (IntegerEvaluation.wrapping range approved used).reindex (fun _ => left - right)
  left := fun _ => left
  right := fun _ => right
  exactSubtraction := fun _ => rfl

theorem wrapping_iff (range : IntegerRange) (left right approved used) :
    IntegerUnderflow (wrapping range left right approved used) () ↔
      left - right < range.lower ∧ ¬ approved (left - right) (some (range.wrap (left - right))) := by
  rw [underflow_iff]
  change (True ∧ _ ∧ ∃ v, some v = some (range.wrap (left - right)) ∧ ¬ approved (left - right) (some v)) ↔ _
  simp

/-- Consumption of the same incorrect result supplies the additional condition
for the view-1000 parent. A store alone does not establish a sensitive use. -/
theorem incorrectCalculation_of_underflow {s : IntegerSubtraction Request} {request : Request}
    (bad : IntegerUnderflow s request)
    (used : ∀ v, s.integer.calculation.produced request (some v) →
      ¬ s.integer.calculation.correct request (some v) →
      ∃ use, s.integer.calculation.consumed request (some v) use) :
    IncorrectCalculation s.integer.calculation request := by
  obtain ⟨scope, _, v, produced, wrong⟩ := (underflow_iff s request).mp bad
  obtain ⟨use, consumed⟩ := used v produced wrong
  exact ⟨scope, some v, use, produced, wrong, consumed⟩

end CWE.IntegerSubtraction
