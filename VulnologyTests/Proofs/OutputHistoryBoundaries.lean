import Vulnology.CWE.OutputHistoryBoundaries

namespace VulnologyTests.Proofs.OutputHistoryBoundaries

theorem case_340_max_chance : (
open CWE CWE.OutputHistory in ∀ (d : FiniteRandomness.Law Nat) (n k : Nat) (positive : 0 < k), GenerationOfPredictableNumbersOrIdentifiers (.observed d) () (Examples.chanceLimit n ⟨k,positive⟩) ↔ (d.concentration .minEntropy).denominator * n < (d.concentration .minEntropy).numerator * k
) :=
CWE.OutputHistory.Examples.chance_iff

theorem case_342_permitted_certainty : (
open CWE CWE.OutputHistory in PredictableExactValueFromPreviousValues (.observed Examples.swatches.series) () [0] ∧ ¬ GenerationOfPredictableNumbersOrIdentifiers (.observed Examples.swatches.series) () (minimumWidth [0] 1)
) :=
CWE.OutputHistory.Examples.exact_within_policy

theorem case_343_permitted_range : (
open CWE CWE.OutputHistory in PredictableValueRangeFromPreviousValues (.observed Examples.swatches.series) () [1] 3 ∧ ¬ GenerationOfPredictableNumbersOrIdentifiers (.observed Examples.swatches.series) () (minimumWidth [1] 2)
) :=
CWE.OutputHistory.Examples.range_within_policy

theorem case_343_range_without_exact : (
open CWE CWE.OutputHistory in PredictableValueRangeFromPreviousValues (.observed Examples.swatches.series) () [1] 3 ∧ ¬ PredictableExactValueFromPreviousValues (.observed Examples.swatches.series) () [1]
) :=
CWE.OutputHistory.Examples.range_without_exact

theorem case_342_already_known_next_value : (
open CWE CWE.OutputHistory in let t : Table Nat := ⟨[([0],9),([1],9)], fun _ => true, true⟩; GenerationOfPredictableNumbersOrIdentifiers (.observed t.series) () (minimumWidth [0] 2) ∧ ¬ PredictableExactValueFromPreviousValues (.observed t.series) () [0] ∧ ¬ PredictableValueRangeFromPreviousValues (.observed t.series) () [0] 2
) :=
CWE.OutputHistory.Examples.known_constant

end VulnologyTests.Proofs.OutputHistoryBoundaries
