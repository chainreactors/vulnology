import Vulnology.Mod.CallerSpecification
import Vulnology.CWE.CWE440ExpectedBehaviorViolation
import Vulnology.Mod.CodingStandards

namespace CWE.CallerSpecification

variable {Context : Type u} {Subject : Type v} {Scenario : Type w}
  {Outcome : Type x} {Specification : Type y}

theorem caller_violation_has_same_expected_behavior_violation
    {m : Model Context Subject Scenario Outcome Specification} {context}
    (wrong : ImproperFollowingOfSpecificationByCaller m context) :
    ∃ specification, ExpectedBehaviorViolation (m.behavior specification) context := by
  rcases wrong with ⟨_, specification, inside, subject, scenario, actual,
    ⟨specified, _⟩, performed, contrary⟩
  exact ⟨specification, inside, subject, scenario, actual, specified, performed, contrary⟩

/-- The catalogue's parent is reached through the corresponding approved
development rule and its observed inspection result. A normative authority
does not by itself establish that an arbitrary rule checker observed a defect. -/
theorem caller_violation_establishes_coding_violation
    {Artifact Site Failure : Type}
    {m : Model Context Subject Scenario Outcome Specification}
    {coding : CodingStandards.Model Artifact Site Failure} {context}
    (rule : Origin → Specification → Conventions.Rule Artifact Site Failure)
    (approved : ∀ origin specification, rule origin specification ∈ coding.assessment.approved)
    (development : ∀ origin specification, coding.isDevelopmentRule (rule origin specification))
    (inspection : ∀ origin specification,
      SpecifiedBehavior.Violation (m.forRequirement origin specification) context →
      (rule origin specification).violated coding.assessment.artifact)
    (wrong : ImproperFollowingOfSpecificationByCaller m context) :
    ImproperAdherenceToCodingStandards coding := by
  rcases wrong with ⟨origin, specification, violated⟩
  exact ⟨rule origin specification, approved origin specification,
    development origin specification, inspection origin specification violated⟩

end CWE.CallerSpecification
