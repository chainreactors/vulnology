import Vulnology.CWE.FinitePrngInput

namespace VulnologyTests.Proofs.FinitePrngInput

theorem case_332_weighted_population : (
open CWE FiniteRandomness in ∀ {V I : Type} [DecidableEq V] (d : Law I) (a u : I → V) (metric : Metric) (s k : Nat), InsufficientEntropyInPrng (PrngInput.fromPopulation d a u) () (PrngInput.minima metric s k) ↔ ((d.mapValues a).concentration metric).belowBits s ∨ ((d.mapValues u).concentration metric).belowBits k
) :=
fun d a u metric s k => CWE.PrngInput.finite_iff d a u metric s k

theorem case_332_other_parent_minimum : (
open CWE FiniteRandomness in let d : Law Bool := ⟨[(false,1),(true,1)], by decide⟩; InsufficientEntropyInPrng (PrngInput.fromPopulation d id id) () (PrngInput.minima .minEntropy 2 1) ∧ ¬ InsufficientEntropy (.observed (d.mapValues id)) () (entropyRule .minEntropy 1)
) :=
by
  constructor
  · rw [CWE.PrngInput.finite_iff]; decide
  · rw [CWE.FiniteRandomness.entropy_iff]; decide

end VulnologyTests.Proofs.FinitePrngInput
