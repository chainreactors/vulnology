import Vulnology.CWE.CallerSpecificationRelations

namespace VulnologyTests.Proofs.CallerSpecificationRelations

theorem case_573_to_710_refinement : (
open CWE in ∀ {Context : Type} {Subject : Type}
  {Scenario : Type} {Outcome : Type} {Specification : Type} {Artifact Site Failure : Type}
  {m : CallerSpecification.Model Context Subject Scenario Outcome Specification}
  {coding : CodingStandards.Model Artifact Site Failure} {context : Context}
  (rule : CallerSpecification.Origin → Specification → Conventions.Rule Artifact Site Failure),
  (∀ (origin : CallerSpecification.Origin) (specification : Specification),
      rule origin specification ∈ coding.assessment.approved) →
    (∀ (origin : CallerSpecification.Origin) (specification : Specification),
        coding.isDevelopmentRule (rule origin specification)) →
      (∀ (origin : CallerSpecification.Origin) (specification : Specification),
          SpecifiedBehavior.Violation (SpecifiedBehavior.RequiredModel.forRequirement m origin specification) context →
            (rule origin specification).violated coding.assessment.artifact) →
        ImproperFollowingOfSpecificationByCaller m context → ImproperAdherenceToCodingStandards coding
) :=
@CWE.CallerSpecification.caller_violation_establishes_coding_violation

end VulnologyTests.Proofs.CallerSpecificationRelations
