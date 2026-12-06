namespace SpecifiedBehavior

/-- Actual behavior and its independently supplied specification are separate.
`specified` records where a specification applies; absence of a specification
must not be interpreted as a specification that forbids every outcome.
Outcomes may include effects, failures or execution traces, not only values. -/
structure Model (Context : Type u) (Subject : Type v) (Scenario : Type w) (Outcome : Type x) where
  inScope : Context → Prop
  specified : Context → Subject → Scenario → Prop
  performs : Context → Subject → Scenario → Outcome → Prop
  conforms : Context → Subject → Scenario → Outcome → Prop

variable {Context : Type u} {Subject : Type v} {Scenario : Type w} {Outcome : Type x}

def Violation (m : Model Context Subject Scenario Outcome) (context : Context) : Prop :=
  m.inScope context ∧ ∃ subject scenario actual,
    m.specified context subject scenario ∧ m.performs context subject scenario actual ∧
    ¬ m.conforms context subject scenario actual

theorem conforming_performances_exclude_violation {m : Model Context Subject Scenario Outcome} {context}
    (conforming : ∀ subject scenario actual, m.specified context subject scenario →
      m.performs context subject scenario actual → m.conforms context subject scenario actual) :
    ¬ Violation m context := by
  rintro ⟨_, subject, scenario, actual, specified, performed, contrary⟩
  exact contrary (conforming subject scenario actual specified performed)

theorem absent_specifications_exclude_attribution {m : Model Context Subject Scenario Outcome} {context}
    (absent : ∀ subject scenario, ¬ m.specified context subject scenario) :
    ¬ Violation m context := by
  rintro ⟨_, subject, scenario, _, specified, _⟩
  exact absent subject scenario specified

theorem absent_performances_exclude_attribution {m : Model Context Subject Scenario Outcome} {context}
    (absent : ∀ subject scenario actual, ¬ m.performs context subject scenario actual) :
    ¬ Violation m context := by
  rintro ⟨_, subject, scenario, actual, _, performed, _⟩
  exact absent subject scenario actual performed

end SpecifiedBehavior
