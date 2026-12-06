import Vulnology.CWE.PreviousOutput
import Vulnology.CWE.FiniteOutputLaw

namespace CWE.OutputHistory
open FiniteRandomness

/-- Each row records previous outputs and the subsequent value for one feasible
execution. Duplicated rows carry no additional possible value. -/
structure Table (V : Type) where
  rows : List (List V × V)
  visible : List V → Bool
  random : Bool

variable {V : Type} [DecidableEq V]

def Table.tickets (t : Table V) (h : List V) : List (V × Nat) :=
  t.rows.map fun (prior, v) => (v, if prior = h then 1 else 0)

def Table.series (t : Table V) : OutputHistory V where
  visible h := t.visible h = true
  possible h v := (h,v) ∈ t.rows
  randomGenerator := t.random = true

theorem Table.positive_iff (t : Table V) (h : List V) (v : V) :
    0 < mass v (t.tickets h) ↔ (h,v) ∈ t.rows := by
  obtain ⟨rows, shown, rng⟩ := t
  unfold tickets
  induction rows with
  | nil => simp [mass]
  | cons row rest ih =>
    obtain ⟨prior, next⟩ := row
    by_cases p : prior = h <;> by_cases q : next = v <;>
      simp_all [mass, Prod.mk.injEq, eq_comm] <;> omega

def Table.space (t : Table V) (h : List V) : ExactRandomSpace V (t.series.possible h) :=
  ⟨support (t.tickets h), support_distinct _, fun v => (mem_support v _).trans (t.positive_iff h v)⟩

theorem Table.width_iff (t : Table V) (h : List V) (n : Nat) :
    width h t.series n ↔ (h ≠ [] ∧ t.visible h = true) ∧ 0 < n ∧ (t.space h).values.length = n := by
  constructor
  · rintro ⟨shown, pos, e, rfl⟩
    exact ⟨shown, pos, (t.space h).same_length e⟩
  · rintro ⟨shown, pos, count⟩
    exact ⟨shown, pos, t.space h, count⟩

theorem Table.minimum_iff (t : Table V) (h : List V) (minimum : Nat) :
    GenerationOfPredictableNumbersOrIdentifiers (.observed t.series) () (minimumWidth h minimum) ↔
    (h ≠ [] ∧ t.visible h = true) ∧ 0 < (t.space h).values.length ∧ (t.space h).values.length < minimum := by
  simp only [GenerationOfPredictableNumbersOrIdentifiers, RandomScheme.observed_iff,
    PredictionLimit.shortfall, minimumWidth, t.width_iff]
  constructor
  · rintro ⟨_, ⟨shown, pos, rfl⟩, below⟩
    exact ⟨shown, pos, below⟩
  · rintro ⟨shown, pos, below⟩
    exact ⟨_, ⟨shown, pos, rfl⟩, below⟩

def Table.excludes (t : Table V) (h : List V) :=
  ∃ row ∈ t.rows, row.1.length = h.length ∧ (h,row.2) ∉ t.rows

instance (t : Table V) (h : List V) : Decidable (t.excludes h) := by
  unfold Table.excludes
  infer_instance

omit [DecidableEq V] in
theorem Table.narrows_iff (t : Table V) (h : List V) : t.series.narrows h ↔ t.excludes h := by
  constructor
  · rintro ⟨prior, v, position, before, after⟩
    exact ⟨(prior,v), before, position, after⟩
  · rintro ⟨⟨prior,v⟩, before, position, after⟩
    exact ⟨prior,v,position,before,after⟩

theorem Table.exact_iff (t : Table V) (h : List V) :
    PredictableExactValueFromPreviousValues (.observed t.series) () h ↔
    t.excludes h ∧ (h ≠ [] ∧ t.visible h = true) ∧ (t.space h).values.length = 1 := by
  simp [PredictableExactValueFromPreviousValues, OutputHistory.exact_iff, t.width_iff, t.narrows_iff]

theorem Table.range_iff (t : Table V) (h : List V) (minimum : Nat) :
    PredictableValueRangeFromPreviousValues (.observed t.series) () h minimum ↔
    t.random = true ∧ t.excludes h ∧ ((h ≠ [] ∧ t.visible h = true) ∧
      0 < (t.space h).values.length ∧ (t.space h).values.length < minimum) := by
  rw [← t.minimum_iff]
  simp only [PredictableValueRangeFromPreviousValues, GenerationOfPredictableNumbersOrIdentifiers,
    RandomScheme.observed_iff, t.narrows_iff]
  rfl

end CWE.OutputHistory
