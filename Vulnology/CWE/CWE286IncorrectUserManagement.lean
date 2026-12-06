import Vulnology.Theories.SpecifiedBehavior

namespace CWE

/-- The context is the product environment (including the management occurrence),
paired with the user being managed. The applicable duty and its observed outcome
are independent. Outcomes may also record a missed change to the user's state. -/
def IncorrectUserManagement
    (m : SpecifiedBehavior.Model (Environment × User) Operation Scenario Outcome)
    (environment : Environment) (user : User) : Prop :=
  SpecifiedBehavior.Violation m (environment, user)

end CWE
