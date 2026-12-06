import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.LockProgress

namespace CWE

/-- CWE-764: more actual lock calls than independently intended for this same
critical-resource/control-flow scope, with an actual acquisition-related anomaly.
A blocking call is recorded once; scheduler retries are not new lock calls. -/
def MultipleLocks (p : LockCallAccounting Machine Event Resource Actor) (initial : Machine) : Prop :=
  ∃ events final resource actor, TransitionSystem.Runs p.step initial events final ∧
    p.inScope resource ∧ p.critical resource ∧
    p.intendedAcquires resource actor < p.acquireCalls final resource actor ∧
    p.unexpectedAcquire final resource actor

end CWE
