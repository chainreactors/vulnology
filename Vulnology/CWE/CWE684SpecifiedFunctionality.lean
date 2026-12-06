import Vulnology.Theories.SpecifiedBehaviorPublication
import Vulnology.CWE.CWE440ExpectedBehaviorViolation

namespace CWE

variable {Context : Type u} {Subject : Type v} {Scenario : Type w}
  {Outcome : Type x} {Specification : Type y}

/-- The code actually violates the same specification that has been published.
Incorrect usage is a potential consequence, not a required observed event. -/
def IncorrectProvisionOfSpecifiedFunctionality
    (m : SpecifiedBehavior.PublishedModel Context Subject Scenario Outcome Specification)
    (context : Context) : Prop := SpecifiedBehavior.PublishedViolation m context

theorem specified_functionality_requires_published_behavior_violation
    {m : SpecifiedBehavior.PublishedModel Context Subject Scenario Outcome Specification} {context}
    (wrong : IncorrectProvisionOfSpecifiedFunctionality m context) :
    ∃ specification, m.published context specification ∧
      ExpectedBehaviorViolation (m.behavior specification) context := wrong

theorem expected_behavior_violation_establishes_684_when_published
    {m : SpecifiedBehavior.PublishedModel Context Subject Scenario Outcome Specification}
    {context specification}
    (published : m.published context specification)
    (wrong : ExpectedBehaviorViolation (m.behavior specification) context) :
    IncorrectProvisionOfSpecifiedFunctionality m context := ⟨specification, published, wrong⟩

end CWE
