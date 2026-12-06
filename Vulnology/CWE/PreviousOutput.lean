import Vulnology.CWE.OutputPredictability

namespace CWE

/-- The possible continuations range over every execution compatible with the
specified prior outputs. Visibility is assessed before the next output. -/
structure OutputHistory (Value : Type) where
  visible : List Value → Prop
  possible : List Value → Value → Prop
  randomGenerator : Prop

def OutputHistory.observed (a : OutputHistory V) (h : List V) := h ≠ [] ∧ a.visible h

/-- Hold the output position and other background information fixed. Prior values
contribute information when they exclude a continuation possible at that position. -/
def OutputHistory.narrows (a : OutputHistory V) (h : List V) :=
  ∃ (prior : List V) (v : V), prior.length = h.length ∧ a.possible prior v ∧ ¬ a.possible h v

def OutputHistory.exact (a : OutputHistory V) (h : List V) :=
  a.observed h ∧ ∃ v, a.possible h v ∧ ∀ w, a.possible h w → w = v

/-- Count possible values, independently of their encodings, numerical distances
or repeated occurrences. An unreachable history cannot yield a reading. -/
def OutputHistory.width (h : List V) (a : OutputHistory V) (n : Nat) : Prop :=
  a.observed h ∧ 0 < n ∧ ∃ e : ExactRandomSpace V (a.possible h), e.values.length = n

def OutputHistory.minimumWidth (h : List V) (minimum : Nat) : PredictionLimit (OutputHistory V) Nat :=
  ⟨width h, (· < minimum)⟩

def PredictableExactValueFromPreviousValues (m : RandomScheme S (OutputHistory V)) (s : S)
    (h : List V) := m.Failure s fun a => a.narrows h ∧ a.exact h

def PredictableValueRangeFromPreviousValues (m : RandomScheme S (OutputHistory V)) (s : S)
    (h : List V) (minimum : Nat) :=
  m.Failure s fun a => a.randomGenerator ∧ a.narrows h ∧ (OutputHistory.minimumWidth h minimum).shortfall a

theorem OutputHistory.exact_iff (a : OutputHistory V) (h : List V) : a.exact h ↔ width h a 1 := by
  constructor
  · rintro ⟨obs, v, existsV, unique⟩
    refine ⟨obs, Nat.zero_lt_succ _, ⟨[v], by simp, ?_⟩, rfl⟩
    intro w
    simp only [List.mem_singleton]
    exact ⟨fun eq => eq ▸ existsV, unique w⟩
  · rintro ⟨obs, _, e, count⟩
    obtain ⟨v, vs⟩ := List.length_eq_one_iff.mp count
    refine ⟨obs, v, (e.complete v).mp (by simp [vs]), ?_⟩
    intro w pw
    simpa [vs] using (e.complete w).mpr pw

theorem OutputHistory.exact_to_limit {m : RandomScheme S (OutputHistory V)} {s h minimum}
    (bad : PredictableExactValueFromPreviousValues m s h) (required : 1 < minimum) :
    GenerationOfPredictableNumbersOrIdentifiers m s (minimumWidth h minimum) := by
  obtain ⟨a, applied, _, exactValue⟩ := bad
  exact ⟨a, applied, 1, (a.exact_iff h).mp exactValue, required⟩

theorem OutputHistory.range_to_limit {m : RandomScheme S (OutputHistory V)} {s h comparison minimum}
    (bad : PredictableValueRangeFromPreviousValues m s h comparison) (required : comparison ≤ minimum) :
    GenerationOfPredictableNumbersOrIdentifiers m s (minimumWidth h minimum) := by
  obtain ⟨a, applied, _, _, n, measured, below⟩ := bad
  exact ⟨a, applied, n, measured, Nat.lt_of_lt_of_le below required⟩

theorem OutputHistory.unit_minimum (m : RandomScheme S (OutputHistory V)) (s : S) (h : List V) :
    ¬ GenerationOfPredictableNumbersOrIdentifiers m s (minimumWidth h 1) := by
  rintro ⟨_, _, n, ⟨_, pos, _⟩, below⟩
  exact Nat.not_lt_of_ge pos below

end CWE
