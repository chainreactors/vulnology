namespace CWE

/-- A context fixes the available power source, billing arrangement and
observation window. Usage may describe energy over time, a power profile, or
another calibrated representation needed by that context's consumption policy. -/
structure PowerRestriction (Context Work Usage : Type) where
  operates : Context → Prop
  limitedSupply : Context → Prop
  autoReplenishes : Context → Prop
  financiallyRestricted : Context → Prop
  requiresMechanism : Context → Prop
  appliesMechanism : Context → Prop
  attainable : Context → Work → Prop
  consumed : Context → Work → Usage
  acceptable : Context → Usage → Prop

abbrev PowerRestriction.Constrained (m : PowerRestriction C W U) (c : C) : Prop :=
  (m.limitedSupply c ∧ ¬ m.autoReplenishes c) ∨ m.financiallyRestricted c

def PowerRestriction.Fails (m : PowerRestriction C W U) (c : C) : Prop :=
  (m.requiresMechanism c ∧ ¬ m.appliesMechanism c) ∨
    ∃ w, m.attainable c w ∧ ¬ m.acceptable c (m.consumed c w)

def ImproperRestrictionOfPowerConsumption (m : PowerRestriction C W U) (c : C) : Prop :=
  m.operates c ∧ m.Constrained c ∧ m.Fails c

theorem PowerRestriction.replenished_without_financial_limit (m : PowerRestriction C W U) (c : C)
    (replenished : m.autoReplenishes c) (noCharge : ¬ m.financiallyRestricted c) :
    ¬ ImproperRestrictionOfPowerConsumption m c := by
  rintro ⟨_, ⟨_, manual⟩ | price, _⟩
  · exact manual replenished
  · exact noCharge price

theorem PowerRestriction.billing_independent (m : PowerRestriction C W U) (c : C)
    (operates : m.operates c) (financial : m.financiallyRestricted c) (failure : m.Fails c) :
    ImproperRestrictionOfPowerConsumption m c := ⟨operates, Or.inr financial, failure⟩

end CWE
