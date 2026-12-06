import Vulnology.CWE.StartupObservation

namespace VulnologyTests.Proofs.StartupObservation

theorem case_455_startup_observation : (
open CWE in ∀ {A : Type} (failed relevant : Bool) (actual : StartupResponse A), NonExitOnFailedInitialization (StartupFailure.observed failed relevant actual) () ↔ failed = true ∧ relevant = true ∧ actual = .continued []
) :=
@CWE.StartupFailure.observed_iff

end VulnologyTests.Proofs.StartupObservation
