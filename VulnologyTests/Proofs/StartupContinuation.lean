import Vulnology.CWE.StartupContinuation

namespace VulnologyTests.Proofs.StartupContinuation

theorem case_455_forbidden_resumption : (
open CWE in ∀ {S F A T L : Type} {m : StartupFailure S F A} {flow : ControlResume.Model S T F L} {s e task loc}, flow.inScope s → flow.specified s task (.detected e) → (m.responded s e (.continued []) → flow.performs s task (.detected e) loc) → (¬ flow.conforms s task (.detected e) loc) → NonExitOnFailedInitializationAt m s e → IncorrectControlFlowScoping flow s
) :=
@CWE.unchanged_startup_at_wrong_location

end VulnologyTests.Proofs.StartupContinuation
