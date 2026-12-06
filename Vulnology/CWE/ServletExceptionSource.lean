import Vulnology.CWE.ServletException
import Vulnology.CWE.JavaErrorTrials
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ServletException

open RuntimeErrorPublication.Java

/-- Selection fixes one application invocation. Publication policy, audience
and the subsequent error dispatch have no bearing on its exceptional exit. -/
def rule : SourceInspection.Rule Report Selection Error Exit where
  inspect r source sr rr selection := do
    r.check source sr rr selection
    let (mode,trial) ← r.select selection
    return ⟨mode.isServlet, trial.escaped⟩
  meaning := Exit.violation
  decideMeaning _ := inferInstance

end CWE.ServletException
