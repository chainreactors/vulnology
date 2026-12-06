import Vulnology.CWE.SessionSphere

namespace VulnologyTests.Proofs.SessionSphere

theorem case_488_provided : (
open CWE CWE.SessionDataBoundary in ExposureOfDataElementToWrongSession (transfer true (some .provided)) ()
) :=
(CWE.SessionDataBoundary.transfer_iff _ _).2 ⟨rfl,rfl⟩

theorem case_488_used_by_session : (
open CWE CWE.SessionDataBoundary in ExposureOfDataElementToWrongSession (transfer true (some .used)) ()
) :=
CWE.SessionDataBoundary.same_actor_boundary.1

theorem case_488_deliberate_sharing : (
open CWE CWE.SessionDataBoundary in ¬ ExposureOfDataElementToWrongSession (transfer false (some .provided)) ()
) :=
fun h => Bool.false_ne_true ((CWE.SessionDataBoundary.transfer_iff _ _).1 h).1

theorem case_488_discarded_selection : (
open CWE CWE.SessionDataBoundary in ¬ ExposureOfDataElementToWrongSession (transfer true none) ()
) :=
by intro h; have absent := ((CWE.SessionDataBoundary.transfer_iff _ _).1 h).2; contradiction

theorem case_488_actor_access : (
open CWE CWE.SessionDataBoundary in ∀ {O S D G A : Type} {m : SessionDataBoundary O S D} (audience : Audience O S D G A) {o}, (∀ a b d k, m.selected o a b d → m.completed o b d k → audience.accessible o b d k) → (∀ a b d k, a ≠ b → m.separate o a b d k → audience.intended o (audience.sphere b) (audience.actor b) d k = some false) → ExposureOfDataElementToWrongSession m o → ExposureOfResourceToWrongSphere (audience.exposure m) o
) :=
@CWE.SessionDataBoundary.to_sphere

theorem case_488_one_actor_two_sessions : (
open CWE CWE.SessionDataBoundary in ExposureOfDataElementToWrongSession (transfer true (some .used)) () ∧ ¬ ExposureOfResourceToWrongSphere oneActor ()
) :=
CWE.SessionDataBoundary.same_actor_boundary

end VulnologyTests.Proofs.SessionSphere
