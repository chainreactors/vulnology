namespace CWE

/-- The selected value, name or reference belongs to one use across its
admitted environments. Variation requirements are supplied independently. -/
structure EnvironmentValueUse (Environment Value : Type) where
  selected : Environment → Value → Prop
  mayVary : Environment → Environment → Prop
  shouldVary : Environment → Environment → Prop

def UseOfInvariantValueInDynamicallyChangingContext (m : EnvironmentValueUse Environment Value) : Prop :=
  ∃ value, (∀ env actual, m.selected env actual → actual = value) ∧
    ∃ first second, first ≠ second ∧ m.selected first value ∧ m.selected second value ∧
      (m.mayVary first second ∨ m.shouldVary first second)

theorem EnvironmentValueUse.different_values_exclude_invariance (m : EnvironmentValueUse Environment Value)
    {a b x y} (first : m.selected a x) (second : m.selected b y) (different : x ≠ y) :
    ¬ UseOfInvariantValueInDynamicallyChangingContext m := by
  rintro ⟨v, fixed, _⟩
  exact different ((fixed _ _ first).trans (fixed _ _ second).symm)

end CWE
