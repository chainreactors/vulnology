namespace MemoryClearing

/-- Overwrite a bounded prefix and preserve the rest of the same storage. -/
def clearPrefix {Value : Type} (cleared : Value) (count : Nat) (values : List Value) : List Value :=
  List.replicate (min count values.length) cleared ++ values.drop count

theorem clearPrefix_full {Value : Type} (cleared : Value) (values : List Value) :
    clearPrefix cleared values.length values = List.replicate values.length cleared := by
  simp [clearPrefix]

theorem clearPrefix_zero {Value : Type} (cleared : Value) (values : List Value) :
    clearPrefix cleared 0 values = values := by
  simp [clearPrefix]

theorem clearPrefix_cons {Value : Type} (cleared head : Value) (count : Nat) (tail : List Value) :
    clearPrefix cleared (count + 1) (head :: tail) = cleared :: clearPrefix cleared count tail := by
  simp [clearPrefix, List.replicate_succ]

/-- If clearing removes every value with an independently selected property,
some formerly selected value is paired with the overwrite value at the same
position. This supplies a causal witness when an optimizer restores that byte. -/
theorem erased_member_has_cleared_pair {Value : Type} (cleared : Value)
    (property : Value → Prop) (count : Nat) (values : List Value)
    (present : ∃ value ∈ values, property value)
    (absent : ∀ value ∈ clearPrefix cleared count values, ¬ property value) :
    ∃ pair ∈ (clearPrefix cleared count values).zip values,
      pair.1 = cleared ∧ property pair.2 := by
  induction values generalizing count with
  | nil => simp at present
  | cons head tail ih =>
    cases count with
    | zero =>
        obtain ⟨value, member, selected⟩ := present
        exact False.elim (absent value (by simpa only [clearPrefix_zero] using member) selected)
    | succ count =>
        simp only [Nat.succ_eq_add_one, clearPrefix_cons, List.zip_cons_cons]
        obtain ⟨value, member, selected⟩ := present
        rcases List.mem_cons.mp member with same | remaining
        · subst value
          exact ⟨(cleared, head), List.mem_cons_self, rfl, selected⟩
        · obtain ⟨pair, member, erased, selected⟩ := ih count ⟨value, remaining, selected⟩
            (fun value member => absent value (by
              simpa only [Nat.succ_eq_add_one, clearPrefix_cons] using List.mem_cons_of_mem cleared member))
          exact ⟨pair, List.mem_cons_of_mem _ member, erased, selected⟩

end MemoryClearing
