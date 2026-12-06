import Vulnology.CWE.WeightedState

namespace CWE.StatePrediction.Examples
open FiniteRandomness

def left : Law Nat := ⟨[(0,3),(1,1)], by decide⟩
def right : Law Nat := ⟨[(0,1),(1,3)], by decide⟩

def sample (state : Bool) : Population Bool Nat :=
  ⟨[(false,left),(state,right)], fun _ => true⟩

theorem same_support : ∀ v,
    (0 < mass v left.tickets ↔ 0 < mass v right.tickets) := by
  intro v
  by_cases zero : v = 0 <;> by_cases one : v = 1 <;>
    simp_all [left, right, mass, eq_comm]

theorem state_gain :
    PredictableFromObservableState (.observed (sample true)) () oneGuess false
      (Concentration.lessThan ⟨2,3⟩) := ((sample true).verdict ..).mpr (by decide)

theorem permitted_gain :
    PredictableFromObservableState (.observed (sample true)) () oneGuess false
      (Concentration.lessThan ⟨2,3⟩) ∧
    ¬ GenerationOfPredictableNumbersOrIdentifiers (.observed (sample true)) ()
      (oneGuess.limit false (Concentration.lessThan ⟨3,4⟩)) := by
  refine ⟨state_gain, ?_⟩
  rintro ⟨t, applied, q, ⟨_, measured⟩, above⟩
  obtain rfl : t = sample true := applied
  have eq : q = ⟨3,4⟩ := Option.some.inj measured.symm
  exact (Concentration.lessThan_irrefl _) (eq ▸ above)

theorem indistinguishable :
    ¬ PredictableFromObservableState (.observed (sample false)) () oneGuess false
      (Concentration.lessThan ⟨0,1⟩) := by
  rw [(sample false).verdict]
  decide

end CWE.StatePrediction.Examples
