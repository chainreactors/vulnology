import Vulnology.CWE.SessionLedger

namespace VulnologyTests.Proofs.SessionLedger

theorem case_488_all_finite_schedules : (
open CWE CWE.SessionDataBoundary in ∀ {S V : Type} [DecidableEq S] {start finish : SessionLedger.State S V}, start.isolated → ∀ {events}, TransitionSystem.Runs SessionLedger.step start events finish → ¬ ExposureOfDataElementToWrongSession (SessionLedger.boundary S V) finish
) :=
@CWE.SessionLedger.safe

end VulnologyTests.Proofs.SessionLedger
