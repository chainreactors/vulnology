/-! Effective dependence of one security decision on actual input fields.
Alternatives hold every other field fixed and must be feasible in the SAME
context. Attacker control is a separate capability, not arbitrary model values.
The decision's authentication/integrity purpose and field meanings belong to
specialized profiles; this shared model has no network assumptions. -/
namespace CWE

structure DecisionInput (Site : Type u) (Field : Type v) (Value : Type w) where
  inScope : Site → Prop
  reached : Site → Prop
  actual : Site → Field → Value
  feasible : Site → (Field → Value) → Prop
  check : Site → (Field → Value) → Option Bool
  canSupply : Site → (Field → Value) → Prop

abbrev DecisionInput.Applies (m : DecisionInput Site Field Value) (site : Site) : Prop :=
  m.inScope site ∧ m.reached site ∧ m.feasible site (m.actual site)

abbrev DecisionInput.AgreeExcept (field : Field) (left right : Field → Value) : Prop :=
  ∀ other, other ≠ field → left other = right other

abbrev DecisionInput.SameExcept (m : DecisionInput Site Field Value) (site : Site)
    (field : Field) (alternative : Field → Value) : Prop :=
  DecisionInput.AgreeExcept field alternative (m.actual site)

abbrev DecisionInput.Depends (m : DecisionInput Site Field Value) (site : Site) (field : Field) : Prop :=
  ∃ alternative, m.feasible site alternative ∧ m.SameExcept site field alternative ∧
    m.check site alternative ≠ m.check site (m.actual site)

abbrev DecisionInput.AttackerControls (m : DecisionInput Site Field Value) (site : Site) (field : Field) : Prop :=
  ∃ alternative, m.feasible site alternative ∧ m.canSupply site alternative ∧
    m.SameExcept site field alternative ∧ alternative field ≠ m.actual site field

theorem independentInput_excludes_dependency {m : DecisionInput Site Field Value} {site field}
    (independent : ∀ alternative, m.feasible site alternative → m.SameExcept site field alternative →
      m.check site alternative = m.check site (m.actual site)) : ¬ m.Depends site field := by
  rintro ⟨alternative, feasible, same, changed⟩
  exact changed (independent alternative feasible same)

theorem fixedInput_excludes_attackerControl {m : DecisionInput Site Field Value} {site field}
    (fixed : ∀ alternative, m.feasible site alternative → m.canSupply site alternative →
      alternative field = m.actual site field) : ¬ m.AttackerControls site field := by
  rintro ⟨alternative, feasible, supplied, _, changed⟩
  exact changed (fixed alternative feasible supplied)

end CWE
