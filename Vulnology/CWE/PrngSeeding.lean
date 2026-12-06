import Vulnology.CWE.RandomScheme

namespace CWE

/-- Each site identifies one generator in one deployed product configuration.
The relation covers every feasible product initialization and its effective
seed argument, including implicit library seeds when independently known. -/
structure PrngSeeding (Site Start Seed : Type) where
  used : Site → Prop
  initializes : Site → Start → Seed → Prop
  isUse : ∀ s i v, initializes s i v → used s

def PrngSeeding.possible (m : PrngSeeding S I V) (s : S) (v : V) : Prop :=
  ∃ i, m.initializes s i v

/-- Obligations may concern seed generation, replacement or custody. The
host supplies evidence for each duty at the same site independently of use. -/
structure SeedDiscipline (Site Duty : Type) where
  requires : Site → Duty → Prop
  fulfills : Site → Duty → Prop

def IncorrectUsageOfPrngSeeds (m : PrngSeeding S I V) (s : S) (p : SeedDiscipline S D) : Prop :=
  m.used s ∧ ∃ d, p.requires s d ∧ ¬ p.fulfills s d

def SameSeedInPrng (m : PrngSeeding S I V) (s : S) : Prop :=
  ∃ v, m.possible s v ∧ ∀ w, m.possible s w → w = v

/-- Predictors see only the observation available before initialization.
The independently reviewed success criterion compares the successful trials
against all feasible trials (e.g. under a specified probability law). -/
structure SeedForecast (Start Seed Observation : Type) where
  before : Start → Observation
  admissible : (Observation → Seed) → Prop
  exceeds : (Start → Seed → Prop) → (Start → Seed → Prop) → Prop

def PredictablePrngSeed (m : PrngSeeding S I V) (s : S) (p : SeedForecast I V O) : Prop :=
  ∃ guess, p.admissible guess ∧
    (∃ i v, m.initializes s i v ∧ guess (p.before i) = v) ∧
    p.exceeds (m.initializes s) (fun i v => m.initializes s i v ∧ guess (p.before i) = v)

def SeedForecast.certainty (before : I → O) (admissible : (O → V) → Prop) : SeedForecast I V O :=
  ⟨before, admissible, fun trials successful => ∀ i v, trials i v → successful i v⟩

def SmallPrngSeedSpace (m : PrngSeeding S I V) (s : S) (minimum : Nat) : Prop :=
  (∃ v, m.possible s v) ∧ ∃ space : ExactRandomSpace V (m.possible s), space.values.length < minimum

/-- A child transfers when the applicable duty excludes precisely this
condition. Generation and protection need not have the same requirements. -/
theorem SeedDiscipline.of_conflict {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D}
    {fault : Prop} {d : D} (used : m.used s) (required : p.requires s d)
    (excludes : p.fulfills s d → ¬ fault) (occurs : fault) : IncorrectUsageOfPrngSeeds m s p :=
  ⟨used, d, required, fun met => excludes met occurs⟩

theorem PrngSeeding.used_of_possible {m : PrngSeeding S I V} {s v} (h : m.possible s v) : m.used s :=
  let ⟨i, init⟩ := h; m.isUse s i v init

theorem PrngSeeding.same_to_management {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D}
    {d : D} (required : p.requires s d) (excludes : p.fulfills s d → ¬ SameSeedInPrng m s)
    (h : SameSeedInPrng m s) : IncorrectUsageOfPrngSeeds m s p :=
  SeedDiscipline.of_conflict (used_of_possible h.choose_spec.1) required excludes h

theorem PrngSeeding.predictable_to_management {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D}
    {forecast : SeedForecast I V O} {d : D} (required : p.requires s d)
    (excludes : p.fulfills s d → ¬ PredictablePrngSeed m s forecast)
    (h : PredictablePrngSeed m s forecast) : IncorrectUsageOfPrngSeeds m s p := by
  apply SeedDiscipline.of_conflict _ required excludes h
  obtain ⟨_, _, ⟨i,v,init,_⟩, _⟩ := h
  exact m.isUse s i v init

theorem PrngSeeding.small_to_management {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D}
    {minimum : Nat} {d : D} (required : p.requires s d)
    (excludes : p.fulfills s d → ¬ SmallPrngSeedSpace m s minimum)
    (h : SmallPrngSeedSpace m s minimum) : IncorrectUsageOfPrngSeeds m s p :=
  SeedDiscipline.of_conflict (used_of_possible h.1.choose_spec) required excludes h

/-- An unmet duty need not affect a consumed output law. The bridge requires
that connection and the security operation's own quality requirement. -/
theorem PrngSeeding.to_random_use {m : PrngSeeding S I V} {s : S} {p : SeedDiscipline S D}
    {output : RandomScheme S L} {use : RandomUse S L} {affected : D → L → Prop}
    (fault : IncorrectUsageOfPrngSeeds m s p) (relies : use.relies s)
    (link : ∀ d, p.requires s d → ¬ p.fulfills s d → output.Failure s (affected d))
    (impact : ∀ d law, p.requires s d → ¬ p.fulfills s d → output.applied s law → affected d law →
      use.consumes s law ∧ ¬ use.adequate s law) : UseOfInsufficientlyRandomValues output s use := by
  obtain ⟨d, required, unmet⟩ := fault.2
  exact RandomScheme.securityUse_of_failure (link d required unmet) relies (fun l => impact d l required unmet)

end CWE
