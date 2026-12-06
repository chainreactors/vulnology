import Vulnology.Theories.BinaryFloat

namespace BinaryFloat

private theorem base_pos (f : Format) : 0 < f.fractionBase := Nat.two_pow_pos _

private theorem increasing_fraction (f : Format) (e : Nat) {a b : Nat} (h : a < b) :
    magnitude f e a < magnitude f e b := by
  simp only [magnitude, Nat.shiftLeft_eq]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos _)
  split <;> omega

private theorem next_exponent (f : Format) (e n : Nat) (hn : n < f.fractionBase) :
    magnitude f e n < magnitude f (e + 1) 0 := by
  cases e with
  | zero =>
    simpa [magnitude, Nat.shiftLeft_eq] using
      Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos f.unitShift)
  | succ e =>
    have h : f.fractionBase + n < f.fractionBase * 2 := by omega
    simpa [magnitude, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      ← Nat.add_assoc] using Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos (f.unitShift + e))

private theorem exponent_order (f : Format) {a b : Nat} (h : a ≤ b) : magnitude f a 0 ≤ magnitude f b 0 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (next_exponent f _ 0 (base_pos f)))

theorem units_strictly_increasing (f : Format) {a b : Nat} (h : a < b) : unitsAt f a < unitsAt f b := by
  have order : a / f.fractionBase ≤ b / f.fractionBase :=
    (Nat.le_div_iff_mul_le (base_pos f)).2 (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.le_of_lt h))
  unfold unitsAt
  by_cases same : a / f.fractionBase = b / f.fractionBase
  · have ra := Nat.mod_add_div a f.fractionBase
    have rb := Nat.mod_add_div b f.fractionBase
    rw [same] at ra ⊢
    apply increasing_fraction
    omega
  · have next : a / f.fractionBase + 1 ≤ b / f.fractionBase := by omega
    have first := next_exponent f (a / f.fractionBase) (a % f.fractionBase) (Nat.mod_lt _ (base_pos f))
    apply Nat.lt_of_lt_of_le first
    apply Nat.le_trans (exponent_order f next)
    by_cases zero : b % f.fractionBase = 0
    · simp [zero]
    · exact Nat.le_of_lt (increasing_fraction f _ (Nat.pos_of_ne_zero zero))

private theorem farther (input candidate near far : Nat) (even : Bool)
    (wins : prefer input candidate near even = true)
    (ordered : (far < near ∧ near < candidate) ∨ (candidate < near ∧ near < far)) :
    prefer input candidate far even = true := by
  simp [prefer] at wins ⊢
  left
  unfold distance at *
  omega

/-- Checking adjacent finite representations is equivalent to comparison
with every other finite magnitude. A tie is accepted only at an even encoding. -/
theorem nearest_iff (f : Format) (input w : Nat) :
    nearest f input w = true ↔ w ≤ f.lastFinite ∧ ∀ j, j ≤ f.lastFinite → j ≠ w →
      prefer input (unitsAt f w) (unitsAt f j) (w % 2 == 0) = true := by
  simp only [nearest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨valid, lo⟩, hi⟩
    refine ⟨valid, ?_⟩
    intro j hj different
    by_cases below : j < w
    · have wins := lo.resolve_left (by omega)
      by_cases adjacent : j = w - 1
      · simpa [adjacent] using wins
      · exact farther _ _ _ _ _ wins (Or.inl ⟨units_strictly_increasing f (by omega),
                                               units_strictly_increasing f (by omega)⟩)
    · have wins := hi.resolve_left (by omega)
      by_cases adjacent : j = w + 1
      · simpa [adjacent] using wins
      · exact farther _ _ _ _ _ wins (Or.inr ⟨units_strictly_increasing f (by omega),
                                               units_strictly_increasing f (by omega)⟩)
  · rintro ⟨valid, all⟩
    refine ⟨⟨valid, ?_⟩, ?_⟩
    · by_cases zero : w = 0
      · exact Or.inl zero
      · exact Or.inr (all _ (by omega) (by omega))
    · by_cases last : w = f.lastFinite
      · exact Or.inl last
      · exact Or.inr (all _ (by omega) (by omega))

/-- Every accepted replay has a finite, same-sign result that wins against
every other finite magnitude, including across exponent boundaries. -/
theorem narrowing_spec {i r : Nat} {values : Int × Int} (ok : narrowing i r = .ok values) :
    ∃ x y, decode .binary64 i = .ok x ∧ decode .binary32 r = .ok y ∧
      x.negative = y.negative ∧ values = (x.units, y.units) ∧
      ∀ j, j ≤ Format.binary32.lastFinite → j ≠ r % Format.binary32.signBit →
        prefer x.magnitude y.magnitude (unitsAt .binary32 j) (r % Format.binary32.signBit % 2 == 0) = true := by
  cases hx : decode .binary64 i with
  | error => simp [narrowing, hx, Bind.bind, Except.bind, Except.pure] at ok
  | ok x =>
    cases hy : decode .binary32 r with
    | error => simp [narrowing, hx, hy, Bind.bind, Except.bind] at ok
    | ok y =>
      simp only [narrowing, hx, hy, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      rename_i sign
      split at ok
      · contradiction
      rename_i rounds
      have near := (nearest_iff .binary32 x.magnitude (r % Format.binary32.signBit)).mp (by simpa using rounds)
      have mag : y.magnitude = unitsAt .binary32 (r % Format.binary32.signBit) := by
        simp only [decode] at hy
        split at hy
        · contradiction
        split at hy
        · contradiction
        cases hy
        rfl
      refine ⟨x, y, rfl, rfl, ?_, ?_, ?_⟩
      · simpa using sign
      · cases ok
        rfl
      · rw [mag]
        exact near.2

end BinaryFloat
