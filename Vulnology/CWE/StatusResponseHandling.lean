import VulnologyExamples.StatusReportingExamples
import Vulnology.Mod.ExceptionalHandling

namespace CWE.StatusExamples

def responseHandling (observed : Result → A) (permits : Result → A → Prop) :
    ExceptionalConditionHandling Result Result A where
  inScope _ := True
  reached _ := True
  unusual _ result := result = .failed
  holds call result := call = result
  responded call result action := call = result ∧ action = some (observed call)
  intended _ result action := ∃ value, action = some value ∧ permits result value

end CWE.StatusExamples
