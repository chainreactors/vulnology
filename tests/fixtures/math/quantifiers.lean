/- The existential witness depends on the universally quantified input. -/
theorem dependent_witness : ∀ n : Nat, ∃ m : Nat, n < m := by
  intro n
  exact ⟨n + 1, Nat.lt_succ_self n⟩
