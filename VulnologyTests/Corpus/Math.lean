/-! Native Lean 4 math corpus tests. -/
namespace VulnologyTests.Corpus.Math

/- Nested assumptions, proof branches, and discharge of local hypotheses. -/
theorem distributivity (P Q R : Prop) :
    (P ∧ (Q ∨ R)) ↔ ((P ∧ Q) ∨ (P ∧ R)) := by
  constructor
  · intro h
    cases h.2 with
    | inl hq => exact Or.inl ⟨h.1, hq⟩
    | inr hr => exact Or.inr ⟨h.1, hr⟩
  · intro h
    cases h with
    | inl hpq => exact ⟨hpq.1, Or.inl hpq.2⟩
    | inr hpr => exact ⟨hpr.1, Or.inr hpr.2⟩

/- The existential witness depends on the universally quantified input. -/
theorem dependent_witness : ∀ n : Nat, ∃ m : Nat, n < m := by
  intro n
  exact ⟨n + 1, Nat.lt_succ_self n⟩

def triangleSum : Nat → Nat
  | 0 => 0
  | n + 1 => triangleSum n + (n + 1)

/- A theorem for every natural number, rather than an unrolled finite instance. -/
theorem gauss_sum (n : Nat) : 2 * triangleSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangleSum, Nat.mul_add, ih, Nat.succ_eq_add_one, Nat.add_mul]
    omega

/- Cantor's diagonal argument, using higher-order predicates and contradiction.
   No classical choice or unproved mathematical axiom is needed. -/
theorem cantor_diagonal {α : Type} (f : α → α → Prop) :
    ¬ (∀ s : α → Prop, ∃ a, f a = s) := by
  intro onto
  obtain ⟨a, ha⟩ := onto (fun x => ¬ f x x)
  have diagonal : f a a ↔ ¬ f a a := Iff.of_eq (congrFun ha a)
  have negative : ¬ f a a := fun positive => (diagonal.mp positive) positive
  exact negative (diagonal.mpr negative)

theorem check_distributivity : (
∀ p q r : Prop, (p ∧ (q ∨ r)) ↔ ((p ∧ q) ∨ (p ∧ r))
) :=
distributivity

theorem check_quantifiers : (
∀ n : Nat, ∃ m : Nat, n < m
) :=
dependent_witness

theorem check_induction : (
∀ n : Nat, 2 * triangleSum n = n * (n + 1)
) :=
gauss_sum

theorem check_cantor : (
∀ {α : Type} (f : α → α → Prop), ¬ (∀ s : α → Prop, ∃ a, f a = s)
) :=
cantor_diagonal

end VulnologyTests.Corpus.Math
