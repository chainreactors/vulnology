import Vulnology.Theories.Material
import Vulnology.CWE.ExclusiveResourceLock
import Vulnology.CWE.QueueLockObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ExclusiveLockSource
open QueueLock

structure Review extends QueueLock.Review where
  exclusive : Option Bool
  deriving Lean.FromJson

structure Evidence where
  observed : Observation
  exclusive : Bool

abbrev Evidence.violation (e : Evidence) := ImproperResourceLocking e.observed.operation e.observed.held
  (fun _ _ => e.exclusive = true) (fun _ _ lock => lock = e.observed.protecting)

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a.toReview
    return ⟨o, ← CheckedInput.require .unknownExclusive a.exclusive⟩
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.ExclusiveLockSource
