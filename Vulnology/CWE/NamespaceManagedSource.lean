import Vulnology.CWE.NamespaceAccessObservation
import Vulnology.CWE.DynamicallyManagedResource
import Vulnology.Theories.SourceInspectionRule

namespace CWE.NamespaceManaged
open NamespaceAccess

structure Evidence extends Observation where
  managed : Bool

def meaning (e : Evidence) := ImproperControlOfDynamicallyManagedCodeResources e.access
  (fun r => r = e.target ∧ e.managed = true) e.target

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a
    return ⟨o,← CheckedInput.require (.missingReview "managed") a.managed⟩
  meaning := meaning
  decideMeaning e := decidable_of_iff (e.managed = true ∧ e.live = true ∧ e.permitted = false ∧ e.touched = true)
    (by simp [meaning,ImproperControlOfDynamicallyManagedCodeResources,e.toObservation.unrestricted_iff])

end CWE.NamespaceManaged
