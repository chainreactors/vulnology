import Vulnology.CWE.StatusReportingExamples
import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace CWE.StatusExamples

def responseDocument (observed : Result → A) (applies : Result → Prop) (permits : Result → A → Prop) :
    SpecifiedBehavior.PublishedModel Result Unit Result A Unit where
  published _ _ := True
  behavior _ := {
    inScope := fun _ => True
    specified := fun call _ result => call = result ∧ applies result
    performs := fun call _ result value => call = result ∧ observed call = value
    conforms := fun _ _ result value => permits result value }

end CWE.StatusExamples
