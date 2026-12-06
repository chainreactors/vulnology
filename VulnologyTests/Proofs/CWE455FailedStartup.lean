import Vulnology.CWE.CWE455FailedStartup

namespace VulnologyTests.Proofs.CWE455FailedStartup

theorem case_455_effective_response : (
open CWE in ∀ {S F A : Type} {m : StartupFailure S F A} {s}, (∀ e, m.holds s e → m.securityRelevant s e → ¬ m.responded s e (.continued [])) → ¬ NonExitOnFailedInitialization m s
) :=
@CWE.handled_startup_excludes_nonexit

end VulnologyTests.Proofs.CWE455FailedStartup
