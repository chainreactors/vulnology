import Vulnology.CWE.PrngSeeding

namespace CWE

/-- A total seed selector in a nonempty launch domain, at a single deployed site. -/
def PrngSeeding.fromSelector [Nonempty I] (select : I → V) : PrngSeeding Unit I V :=
  ⟨fun _ => True, fun _ i v => select i = v, fun _ _ _ _ => trivial⟩

theorem PrngSeeding.fixed_selector [Nonempty I] (select : I → V) :
    SameSeedInPrng (fromSelector select) () ↔ ∃ v, ∀ i, select i = v := by
  obtain ⟨first⟩ := ‹Nonempty I›
  constructor
  · rintro ⟨v, _, unique⟩
    exact ⟨v, fun i => unique _ ⟨i, rfl⟩⟩
  · rintro ⟨v, all⟩
    exact ⟨v, ⟨first, all first⟩, fun _ ⟨i, used⟩ => used ▸ all i⟩

theorem PrngSeeding.certain_selector [Nonempty I] (select : I → V) (prior : I → O)
    (allowed : (O → V) → Prop) :
    PredictablePrngSeed (fromSelector select) () (.certainty prior allowed) ↔
      ∃ guess, allowed guess ∧ ∀ i, guess (prior i) = select i := by
  obtain ⟨first⟩ := ‹Nonempty I›
  constructor
  · rintro ⟨guess, ok, _, all⟩
    exact ⟨guess, ok, fun i => (all i _ rfl).2⟩
  · rintro ⟨guess, ok, all⟩
    exact ⟨guess, ok, ⟨first, _, rfl, all first⟩, fun i v init => ⟨init, (all i).trans init⟩⟩

theorem PrngSeeding.exact_size {m : PrngSeeding S I V} {s : S}
    (space : ExactRandomSpace V (m.possible s)) (populated : ∃ v, m.possible s v) (minimum : Nat) :
    SmallPrngSeedSpace m s minimum ↔ space.values.length < minimum := by
  constructor
  · rintro ⟨_, other, short⟩
    rwa [← other.same_length space]
  · exact fun short => ⟨populated, space, short⟩

/-- Predicate on one site with one independently specified requirement. -/
def SeedDiscipline.single (requires fulfills : S → Prop) : SeedDiscipline S Unit :=
  ⟨fun s _ => requires s, fun s _ => fulfills s⟩

theorem SeedDiscipline.single_iff {m : PrngSeeding S I V} {s : S} (requires fulfills : S → Prop) :
    IncorrectUsageOfPrngSeeds m s (single requires fulfills) ↔
      m.used s ∧ requires s ∧ ¬ fulfills s := by
  simp [IncorrectUsageOfPrngSeeds, single]

end CWE
