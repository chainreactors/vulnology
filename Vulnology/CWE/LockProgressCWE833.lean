import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.LockProgressCWE765

namespace CWE

/-- CWE-833: a feasible execution reaches a closed circular wait of multiple
threads/executable segments for necessary locks. This does not equate deadlock
with one observed blocked call, a self lock, starvation, or an empty schedule. -/
def Deadlock (p : LockProgress Machine Event Lock Actor) (initial : Machine) : Prop :=
  ∃ events final, TransitionSystem.Runs p.step initial events final ∧ p.Deadlocked final

end CWE
