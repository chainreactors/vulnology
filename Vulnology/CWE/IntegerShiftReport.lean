import Vulnology.CWE.IntegerShiftExamples
import Vulnology.Theories.InvocationReport

namespace CWE.IntegerShiftReport

open IntegerShiftProtocol

abbrev Report := Witness.InvocationReport Request (Result) (fun _ => Bool) Audit

abbrev approved : Request → List Audit → Report :=
  Witness.InvocationReport.fromExecution (execute repaired)

end CWE.IntegerShiftReport
