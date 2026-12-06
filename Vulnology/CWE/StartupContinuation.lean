import Vulnology.CWE.CWE455FailedStartup
import Vulnology.CWE.CWE705ControlFlowScoping

namespace CWE

theorem unchanged_startup_at_wrong_location {m : StartupFailure S F A}
    {flow : ControlResume.Model S T F L} {s e task loc}
    (scope : flow.inScope s) (specified : flow.specified s task (.detected e))
    (resume : m.responded s e (.continued []) → flow.performs s task (.detected e) loc)
    (forbidden : ¬ flow.conforms s task (.detected e) loc)
    (bad : NonExitOnFailedInitializationAt m s e) : IncorrectControlFlowScoping flow s :=
  ⟨scope, task, .detected e, loc, specified, resume bad.2.2.2.2.2, forbidden⟩

end CWE
