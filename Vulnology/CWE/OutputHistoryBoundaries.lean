import Vulnology.CWE.FiniteOutputHistory
import Vulnology.CWE.ChanceComparison

namespace CWE.OutputHistory.Examples
open FiniteRandomness

def swatches : Table Nat := ⟨[([0],10),([0],10),([1],11),([1],12)], fun _ => true, true⟩

theorem exact_within_policy :
    PredictableExactValueFromPreviousValues (.observed swatches.series) () [0] ∧
    ¬ GenerationOfPredictableNumbersOrIdentifiers (.observed swatches.series) () (minimumWidth [0] 1) :=
  ⟨(swatches.exact_iff [0]).mpr (by decide), unit_minimum (.observed swatches.series) () [0]⟩

theorem range_within_policy :
    PredictableValueRangeFromPreviousValues (.observed swatches.series) () [1] 3 ∧
    ¬ GenerationOfPredictableNumbersOrIdentifiers (.observed swatches.series) () (minimumWidth [1] 2) := by
  rw [swatches.range_iff, swatches.minimum_iff]
  decide

theorem range_without_exact :
    PredictableValueRangeFromPreviousValues (.observed swatches.series) () [1] 3 ∧
    ¬ PredictableExactValueFromPreviousValues (.observed swatches.series) () [1] := by
  rw [swatches.range_iff, swatches.exact_iff]
  decide

/-- Both histories already had the same one possible continuation. -/
theorem known_constant :
    let t : Table Nat := ⟨[([0],9),([1],9)], fun _ => true, true⟩
    GenerationOfPredictableNumbersOrIdentifiers (.observed t.series) () (minimumWidth [0] 2) ∧
    ¬ PredictableExactValueFromPreviousValues (.observed t.series) () [0] ∧
    ¬ PredictableValueRangeFromPreviousValues (.observed t.series) () [0] 2 := by
  intro t
  rw [t.minimum_iff, t.exact_iff, t.range_iff]
  decide +revert

/-- The same parent also admits a probability criterion. The bound is strict
and its denominator is positive; repeated outcomes contribute their full mass. -/
def chanceLimit (numerator : Nat) (denominator : {k : Nat // 0 < k}) :
    PredictionLimit (Law Nat) Concentration where
  measured law q := q = law.concentration .minEntropy
  exceeds q := (Concentration.mk numerator denominator.val).lessThan q

theorem chance_iff (d : Law Nat) (n k : Nat) (positive : 0 < k) :
    GenerationOfPredictableNumbersOrIdentifiers (.observed d) () (chanceLimit n ⟨k, positive⟩) ↔
      (d.concentration .minEntropy).denominator * n < (d.concentration .minEntropy).numerator * k := by
  simp [GenerationOfPredictableNumbersOrIdentifiers, PredictionLimit.shortfall, chanceLimit, Concentration.lessThan]

end CWE.OutputHistory.Examples
