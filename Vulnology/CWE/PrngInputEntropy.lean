import Vulnology.CWE.RandomScheme

namespace CWE

inductive EntropyInput where
  | available | used
  deriving DecidableEq

/-- Both material laws belong to the same generator at the same site. Available
material is the source accessible for generation, including material it ignores. -/
structure PrngInput (Site Generator Law : Type) where
  generators : RandomScheme Site Generator
  pseudorandom : Generator → Prop
  material : Generator → EntropyInput → RandomScheme Site Law

def InsufficientEntropyInPrng (m : PrngInput S G L) (s : S)
    (requirement : EntropyInput → EntropyRule L R T) : Prop :=
  ∃ g, m.generators.applied s g ∧ m.pseudorandom g ∧
    ∃ stage, InsufficientEntropy (m.material g stage) s (requirement stage)

/-- CWE-331 for a specified source requires that it produced the deficient
material and that the same measurement violates its own requirement. -/
theorem PrngInput.to_entropy {m : PrngInput S G L} {s : S} {r : EntropyInput → EntropyRule L R T}
    {producer : RandomScheme S L} {limit : EntropyRule L R' T'}
    (bad : InsufficientEntropyInPrng m s r)
    (link : ∀ g stage law, m.generators.applied s g → m.pseudorandom g →
      (m.material g stage).applied s law → (r stage).shortfall law →
      producer.applied s law ∧ limit.shortfall law) : InsufficientEntropy producer s limit := by
  obtain ⟨g, active, prng, stage, law, present, short⟩ := bad
  exact ⟨law, link g stage law active prng present short⟩

theorem PrngInput.no_prng {m : PrngInput S G L} {s : S}
    (absent : ∀ g, m.generators.applied s g → ¬ m.pseudorandom g) (r : EntropyInput → EntropyRule L R T) :
    ¬ InsufficientEntropyInPrng m s r :=
  fun ⟨g, active, prng, _⟩ => absent g active prng

theorem PrngInput.no_reading {m : PrngInput S G L} {s : S} {r : EntropyInput → EntropyRule L R T}
    (unknown : ∀ g stage law, m.generators.applied s g → m.pseudorandom g →
      (m.material g stage).applied s law → (r stage).measure law = none) :
    ¬ InsufficientEntropyInPrng m s r := by
  rintro ⟨g, active, prng, stage, law, present, value, measured, _⟩
  rw [unknown g stage law active prng present] at measured
  cases measured

/-- One observed PRNG and the two laws assessed at its invocation. -/
def PrngInput.observed (available used : L) : PrngInput Unit Unit L where
  generators := .observed ()
  pseudorandom := fun _ => True
  material _ stage := .observed (match stage with | .available => available | .used => used)

theorem PrngInput.observed_iff (available used : L) (r : EntropyInput → EntropyRule L R T) :
    InsufficientEntropyInPrng (observed available used) () r ↔
      (r .available).shortfall available ∨ (r .used).shortfall used := by
  constructor
  · rintro ⟨_, _, _, stage, short⟩
    cases stage with
    | available => exact Or.inl ((RandomScheme.observed_iff ..).mp short)
    | used => exact Or.inr ((RandomScheme.observed_iff ..).mp short)
  · rintro (h | h)
    · exact ⟨(), rfl, trivial, .available, (RandomScheme.observed_iff ..).mpr h⟩
    · exact ⟨(), rfl, trivial, .used, (RandomScheme.observed_iff ..).mpr h⟩

end CWE
