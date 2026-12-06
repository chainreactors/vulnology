import Vulnology.Theories.SpecifiedBehavior

namespace CWE

variable {Context : Type u} {Subject : Type v} {Scenario : Type w} {Outcome : Type x}

/-- A feature, API or function actually performs contrary to its independently
known specification. No security difference, hostile input, second component
or downstream action is required by CWE-440's definition. -/
def ExpectedBehaviorViolation (m : SpecifiedBehavior.Model Context Subject Scenario Outcome)
    (context : Context) : Prop := SpecifiedBehavior.Violation m context

end CWE
