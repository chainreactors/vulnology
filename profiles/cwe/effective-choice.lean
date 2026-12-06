namespace CWE.EffectiveChoice

/-- Two choices available to the same actor in the same context yield
distinct effective values. An absent result supplies no value. -/
def Changes (canSupply : C → Prop) (effective : C → Option V) (a b : C) : Prop :=
  canSupply a ∧ canSupply b ∧ ∃ x y, effective a = some x ∧ effective b = some y ∧ x ≠ y

end CWE.EffectiveChoice
