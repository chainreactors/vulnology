import Vulnology.CWE.CookieSecurityExamples
import Vulnology.Theories.InvocationReport

namespace CWE.CookieSecurityReport

open CookieSecurityProtocol

abbrev Report := Witness.InvocationReport Request (fun r => Result r.id r.cookie r.context.id) (fun _ => Bool) Audit

abbrev approved : Request → List Audit → Report :=
  Witness.InvocationReport.fromExecution (execute repaired)

end CWE.CookieSecurityReport
