import Vulnology.CWE.NamespaceAccessObservation
import Vulnology.CWE.ObjectAttributeUpdate
import Vulnology.Theories.SourceInspectionRule

namespace CWE.NamespaceAttribute
open NamespaceAccess

structure Evidence extends Observation where
  upstream : Bool

def Evidence.batch (e : Evidence) : AttributeUpdate Unit String String where
  upstream := e.upstream = true
  specifies _ field := field ∈ e.keys
  binds _ field resource := field = resource ∧ e.owner = .object ∧ e.dynamic = true

theorem Evidence.selected_iff (e : Evidence) : e.batch.selects () e.target ↔
    e.owner = .object ∧ e.dynamic = true ∧ e.target ∈ e.keys ∧ ∃ other ∈ e.keys, other ≠ e.target := by
  constructor
  · rintro ⟨f,g,first,second,distinct,target,object,dynamic⟩
    subst f
    exact ⟨object,dynamic,first,g,second,Ne.symm distinct⟩
  · rintro ⟨object,dynamic,first,g,second,distinct⟩
    exact ⟨e.target,g,first,second,Ne.symm distinct,rfl,object,dynamic⟩

def meaning (e : Evidence) := ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes
  e.access e.batch () e.target

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a
    return ⟨o,← CheckedInput.require (.missingReview "upstream") a.upstream⟩
  meaning := meaning
  decideMeaning e := decidable_of_iff (e.upstream = true ∧
    (e.owner = .object ∧ e.dynamic = true ∧ e.target ∈ e.keys ∧ ∃ other ∈ e.keys, other ≠ e.target) ∧
    (e.operation = .write ∧ e.live = true ∧ e.permitted = false ∧ e.touched = true)) (by
      change _ ↔ e.upstream = true ∧ e.batch.selects () e.target ∧ UnauthorizedAccess (e.control .write) e.target
      rw [e.selected_iff,e.toObservation.denied_iff])

end CWE.NamespaceAttribute
