import Vulnology.CWE.PrngSeeding

namespace VulnologyTests.Proofs.PrngSeeding

theorem case_336_seed_management_duty : (
open CWE in ∀ {S I V D : Type} {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D} {d : D}, p.requires s d → (p.fulfills s d → ¬ SameSeedInPrng m s) → SameSeedInPrng m s → IncorrectUsageOfPrngSeeds m s p
) :=
fun required excludes h => CWE.PrngSeeding.same_to_management required excludes h

theorem case_337_seed_management_duty : (
open CWE in ∀ {S I V D : Type} {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D} {O : Type} {forecast : SeedForecast I V O} {d : D}, p.requires s d → (p.fulfills s d → ¬ PredictablePrngSeed m s forecast) → PredictablePrngSeed m s forecast → IncorrectUsageOfPrngSeeds m s p
) :=
fun required excludes h => CWE.PrngSeeding.predictable_to_management required excludes h

theorem case_339_seed_management_duty : (
open CWE in ∀ {S I V D : Type} {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D} {minimum : Nat} {d : D}, p.requires s d → (p.fulfills s d → ¬ SmallPrngSeedSpace m s minimum) → SmallPrngSeedSpace m s minimum → IncorrectUsageOfPrngSeeds m s p
) :=
fun required excludes h => CWE.PrngSeeding.small_to_management required excludes h

theorem case_335_affected_output_use : (
open CWE in ∀ {S I V D : Type} {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D} {L : Type} {output : RandomScheme S L} {use : RandomUse S L} {affected : D → L → Prop}, IncorrectUsageOfPrngSeeds m s p → use.relies s → (∀ d, p.requires s d → ¬ p.fulfills s d → output.Failure s (affected d)) → (∀ d law, p.requires s d → ¬ p.fulfills s d → output.applied s law → affected d law → use.consumes s law ∧ ¬ use.adequate s law) → UseOfInsufficientlyRandomValues output s use
) :=
fun fault relies link impact => CWE.PrngSeeding.to_random_use fault relies link impact

end VulnologyTests.Proofs.PrngSeeding
