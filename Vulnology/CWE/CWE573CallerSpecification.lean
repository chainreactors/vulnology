import Vulnology.Theories.RequiredSpecification
import Vulnology.CWE.CallerSpecification

namespace CWE

/-- The product's use violates a specification required by its implementation
language, environment, framework, protocol or platform. A completed omission
can be an outcome; an unavailable observation is not an observed omission.
Publication, exploitation and downstream damage are not additional premises. -/
def ImproperFollowingOfSpecificationByCaller
    {Context : Type u} {Subject : Type v} {Scenario : Type w} {Outcome : Type x} {Specification : Type y}
    (m : CallerSpecification.Model Context Subject Scenario Outcome Specification)
    (context : Context) : Prop := SpecifiedBehavior.RequiredViolation m context

end CWE
