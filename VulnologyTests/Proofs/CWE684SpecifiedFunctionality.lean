import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace VulnologyTests.Proofs.CWE684SpecifiedFunctionality

theorem case_440_to_684_refinement : (
open CWE in ∀ {Context : Type} {Subject : Type}
  {Scenario : Type} {Outcome : Type} {Specification : Type}
  {m : SpecifiedBehavior.PublishedModel Context Subject Scenario Outcome Specification} {context : Context}
  {specification : Specification},
  m.published context specification →
    ExpectedBehaviorViolation (m.behavior specification) context →
      IncorrectProvisionOfSpecifiedFunctionality m context
) :=
@CWE.expected_behavior_violation_establishes_684_when_published

end VulnologyTests.Proofs.CWE684SpecifiedFunctionality
