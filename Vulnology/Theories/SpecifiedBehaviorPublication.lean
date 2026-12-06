import Vulnology.Theories.SpecifiedBehavior

namespace SpecifiedBehavior

/-- Publication refers to the same independently identified specification used
to interpret behavior. An unrelated published document cannot supply this fact.
Publication is separate from a specification's existence or conformance. -/
structure PublishedModel (Context : Type u) (Subject : Type v) (Scenario : Type w)
    (Outcome : Type x) (Specification : Type y) where
  behavior : Specification → Model Context Subject Scenario Outcome
  published : Context → Specification → Prop

variable {Context : Type u} {Subject : Type v} {Scenario : Type w}
  {Outcome : Type x} {Specification : Type y}

def PublishedViolation (m : PublishedModel Context Subject Scenario Outcome Specification)
    (context : Context) : Prop :=
  ∃ specification, m.published context specification ∧ Violation (m.behavior specification) context

theorem published_violation_has_same_specification
    {m : PublishedModel Context Subject Scenario Outcome Specification} {context}
    (wrong : PublishedViolation m context) :
    ∃ specification, m.published context specification ∧ Violation (m.behavior specification) context := wrong

theorem violation_of_published_specification
    {m : PublishedModel Context Subject Scenario Outcome Specification} {context specification}
    (published : m.published context specification)
    (wrong : Violation (m.behavior specification) context) : PublishedViolation m context :=
  ⟨specification, published, wrong⟩

theorem unpublished_specifications_exclude_attribution
    {m : PublishedModel Context Subject Scenario Outcome Specification} {context}
    (unpublished : ∀ specification, ¬ m.published context specification) :
    ¬ PublishedViolation m context := by
  rintro ⟨specification, published, _⟩
  exact unpublished specification published

theorem conforming_published_specifications_exclude_violation
    {m : PublishedModel Context Subject Scenario Outcome Specification} {context}
    (conforming : ∀ specification, m.published context specification →
      ¬ Violation (m.behavior specification) context) : ¬ PublishedViolation m context := by
  rintro ⟨specification, published, wrong⟩
  exact conforming specification published wrong

end SpecifiedBehavior
