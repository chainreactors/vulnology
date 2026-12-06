import Vulnology.CWE.StatePredictionBoundaries

namespace VulnologyTests.Proofs.StatePredictionBoundaries

theorem case_341_same_support : (
open CWE StatePrediction FiniteRandomness StatePrediction.Examples in ∀ v, (0 < mass v left.tickets ↔ 0 < mass v right.tickets)
) :=
CWE.StatePrediction.Examples.same_support

theorem case_341_conditional_gain : (
open CWE StatePrediction FiniteRandomness StatePrediction.Examples in PredictableFromObservableState (.observed (sample true)) () oneGuess false (Concentration.lessThan ⟨2,3⟩)
) :=
CWE.StatePrediction.Examples.state_gain

theorem case_341_permitted_gain : (
open CWE StatePrediction FiniteRandomness StatePrediction.Examples in PredictableFromObservableState (.observed (sample true)) () oneGuess false (Concentration.lessThan ⟨2,3⟩) ∧ ¬ GenerationOfPredictableNumbersOrIdentifiers (.observed (sample true)) () (oneGuess.limit false (Concentration.lessThan ⟨3,4⟩))
) :=
CWE.StatePrediction.Examples.permitted_gain

theorem case_341_pooled_observations : (
open CWE StatePrediction FiniteRandomness StatePrediction.Examples in ¬ PredictableFromObservableState (.observed (sample false)) () oneGuess false (Concentration.lessThan ⟨0,1⟩)
) :=
CWE.StatePrediction.Examples.indistinguishable

end VulnologyTests.Proofs.StatePredictionBoundaries
