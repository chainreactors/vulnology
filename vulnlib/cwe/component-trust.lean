namespace CWE

/-- One product configuration and assessment time. A requirement can express
an individual expectation or a policy combining several assurance dimensions. -/
structure ComponentTrust (Component Expectation : Type) where
  part : Component → Prop
  uses : Component → Prop
  expects : Component → Expectation → Prop
  sufficient : Component → Expectation → Prop

def ComponentTrust.compositeUse (m : ComponentTrust C E) (c : C) : Prop :=
  m.part c ∧ m.uses c ∧ ∃ other, m.part other ∧ other ≠ c

def RelianceOnInsufficientlyTrustworthyComponent (m : ComponentTrust C E) (c : C) : Prop :=
  m.compositeUse c ∧ ∃ e, m.expects c e ∧ ¬ m.sufficient c e

theorem sufficient_for_expectations_excludes_1357 {m : ComponentTrust C E} {c}
    (adequate : ∀ e, m.expects c e → m.sufficient c e) :
    ¬ RelianceOnInsufficientlyTrustworthyComponent m c := by
  rintro ⟨_, e, required, missing⟩
  exact missing (adequate e required)

end CWE
