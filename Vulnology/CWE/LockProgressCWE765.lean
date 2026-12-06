import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.LockProgressCWE764

namespace CWE

/-- CWE-765: more actual unlock calls than independently intended for this
critical-resource/control-flow scope, causing an actual release-related anomaly.
An unlock attempt is not automatically a successful ownership release. -/
def MultipleUnlocks (p : LockCallAccounting Machine Event Resource Actor) (initial : Machine) : Prop :=
  ∃ events final resource actor, TransitionSystem.Runs p.step initial events final ∧
    p.inScope resource ∧ p.critical resource ∧
    p.intendedReleases resource actor < p.releaseCalls final resource actor ∧
    p.unexpectedRelease final resource actor

end CWE
