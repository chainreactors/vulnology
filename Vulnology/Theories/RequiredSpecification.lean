import Vulnology.Theories.SpecifiedBehavior

namespace SpecifiedBehavior

/-- A normative requirement belongs to the same subject, use scenario,
authority and specification. The mere existence of a document does not
establish that it is required for an unrelated use of the product. -/
structure RequiredModel (Context : Type u) (Subject : Type v) (Scenario : Type w)
    (Outcome : Type x) (Authority : Type y) (Specification : Type z) where
  behavior : Specification → Model Context Subject Scenario Outcome
  required : Context → Subject → Scenario → Authority → Specification → Prop

variable {Context : Type u} {Subject : Type v} {Scenario : Type w}
  {Outcome : Type x} {Authority : Type y} {Specification : Type z}

def RequiredModel.forRequirement
    (m : RequiredModel Context Subject Scenario Outcome Authority Specification)
    (authority : Authority) (specification : Specification) : Model Context Subject Scenario Outcome where
  inScope := (m.behavior specification).inScope
  specified context subject scenario := (m.behavior specification).specified context subject scenario ∧
    m.required context subject scenario authority specification
  performs := (m.behavior specification).performs
  conforms := (m.behavior specification).conforms

def RequiredViolation (m : RequiredModel Context Subject Scenario Outcome Authority Specification)
    (context : Context) : Prop :=
  ∃ authority specification, Violation (m.forRequirement authority specification) context

theorem required_violation_has_matching_behavior
    {m : RequiredModel Context Subject Scenario Outcome Authority Specification} {context}
    (wrong : RequiredViolation m context) :
    ∃ authority specification subject scenario actual,
      (m.behavior specification).inScope context ∧
      (m.behavior specification).specified context subject scenario ∧
      m.required context subject scenario authority specification ∧
      (m.behavior specification).performs context subject scenario actual ∧
      ¬ (m.behavior specification).conforms context subject scenario actual := by
  rcases wrong with ⟨authority, specification, inside, subject, scenario, actual,
    ⟨specified, required⟩, performed, contrary⟩
  exact ⟨authority, specification, subject, scenario, actual,
    inside, specified, required, performed, contrary⟩

theorem no_requirements_excludes_attribution
    {m : RequiredModel Context Subject Scenario Outcome Authority Specification} {context}
    (absent : ∀ subject scenario authority specification,
      ¬ m.required context subject scenario authority specification) : ¬ RequiredViolation m context := by
  rintro ⟨authority, specification, _, subject, scenario, _, ⟨_, required⟩, _⟩
  exact absent subject scenario authority specification required

theorem conforming_required_behaviors_exclude_violation
    {m : RequiredModel Context Subject Scenario Outcome Authority Specification} {context}
    (conforming : ∀ authority specification subject scenario actual,
      (m.behavior specification).specified context subject scenario →
      m.required context subject scenario authority specification →
      (m.behavior specification).performs context subject scenario actual →
      (m.behavior specification).conforms context subject scenario actual) : ¬ RequiredViolation m context := by
  rintro ⟨authority, specification, _, subject, scenario, actual, ⟨specified, required⟩, performed, contrary⟩
  exact contrary (conforming authority specification subject scenario actual specified required performed)

end SpecifiedBehavior
