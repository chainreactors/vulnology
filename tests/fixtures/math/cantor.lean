/- Cantor's diagonal argument, using higher-order predicates and contradiction.
   No classical choice or unproved mathematical axiom is needed. -/
theorem cantor_diagonal {α : Type} (f : α → α → Prop) :
    ¬ (∀ s : α → Prop, ∃ a, f a = s) := by
  intro onto
  obtain ⟨a, ha⟩ := onto (fun x => ¬ f x x)
  have diagonal : f a a ↔ ¬ f a a := Iff.of_eq (congrFun ha a)
  have negative : ¬ f a a := fun positive => (diagonal.mp positive) positive
  exact negative (diagonal.mpr negative)
