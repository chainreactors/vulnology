import Vulnology.CWE.DataProtectionProtocol
import Vulnology.Theories.InvocationReport

namespace CWE.DataProtectionReport

open DataProtectionProtocol

abbrev Report := Witness.InvocationReport Request (fun r => Result r.occurrence r.location) (fun r => Except ObservationFailure (Artifact r.occurrence r.location)) Audit

abbrev approved : Request → List Audit → Report :=
  Witness.InvocationReport.fromExecution (execute repaired)

end CWE.DataProtectionReport
