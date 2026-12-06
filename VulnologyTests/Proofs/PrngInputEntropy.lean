import Vulnology.CWE.PrngInputEntropy

namespace VulnologyTests.Proofs.PrngInputEntropy

theorem case_332_to_331 : (
open CWE in ∀ {S G L R T R' T' : Type} {m : PrngInput S G L} {s : S} {r : EntropyInput → EntropyRule L R T} {producer : RandomScheme S L} {limit : EntropyRule L R' T'}, InsufficientEntropyInPrng m s r → (∀ g stage law, m.generators.applied s g → m.pseudorandom g → (m.material g stage).applied s law → (r stage).shortfall law → producer.applied s law ∧ limit.shortfall law) → InsufficientEntropy producer s limit
) :=
@CWE.PrngInput.to_entropy

theorem case_332_requires_prng : (
open CWE in ∀ {S G L R T : Type} {m : PrngInput S G L} {s : S} , (∀ g, m.generators.applied s g → ¬ m.pseudorandom g) → ∀ r : EntropyInput → EntropyRule L R T, ¬ InsufficientEntropyInPrng m s r
) :=
@CWE.PrngInput.no_prng

theorem case_332_unmeasured : (
open CWE in ∀ {S G L R T : Type} {m : PrngInput S G L} {s : S} {r : EntropyInput → EntropyRule L R T}, (∀ g stage law, m.generators.applied s g → m.pseudorandom g → (m.material g stage).applied s law → (r stage).measure law = none) → ¬ InsufficientEntropyInPrng m s r
) :=
@CWE.PrngInput.no_reading

theorem case_332_material_stages : (
open CWE in ∀ {L R T : Type} (a b : L) (r : EntropyInput → EntropyRule L R T), InsufficientEntropyInPrng (PrngInput.observed a b) () r ↔ (r .available).shortfall a ∨ (r .used).shortfall b
) :=
@CWE.PrngInput.observed_iff

end VulnologyTests.Proofs.PrngInputEntropy
