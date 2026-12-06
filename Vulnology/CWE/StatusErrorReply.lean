import VulnologyExamples.StatusReportingExamples
import Vulnology.CWE.ErrorHandlingPolicyModel

namespace CWE.StatusExamples

def signal : Status → Option Bool
  | .ok => some false
  | .failure | .retry => some true
  | .diagnostic => none

def producer (run : Result → Trace) : ErrorReplyReporting Result Result Status :=
  ⟨(reporting run).inScope, (reporting run).executed, (· = .failed), (reporting run).reported, signal⟩

theorem acknowledged_failure : MissingReportOfErrorCondition (producer (execute (fun _ => .ok))) .failed :=
  ⟨trivial, .failed, .ok, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

end CWE.StatusExamples
