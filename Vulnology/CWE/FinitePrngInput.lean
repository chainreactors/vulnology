import Vulnology.CWE.PrngInputEntropy
import Vulnology.CWE.FiniteOutputLaw

namespace CWE
open FiniteRandomness

def PrngInput.fromPopulation (d : Law I) (available used : I → V) :=
  observed (d.mapValues available) (d.mapValues used)

def PrngInput.minima [DecidableEq V] (metric : Metric) (supply intake : Nat) :
    EntropyInput → EntropyRule (Law V) Concentration Nat
  | .available => entropyRule metric supply
  | .used => entropyRule metric intake

theorem PrngInput.finite_iff [DecidableEq V] (d : Law I) (available used : I → V)
    (metric : Metric) (supply intake : Nat) :
    InsufficientEntropyInPrng (fromPopulation d available used) () (minima metric supply intake) ↔
      ((d.mapValues available).concentration metric).belowBits supply ∨
      ((d.mapValues used).concentration metric).belowBits intake := by
  rw [fromPopulation, observed_iff]
  simp [minima, EntropyRule.shortfall, entropyRule]

end CWE
