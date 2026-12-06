import Vulnology.CWE.SharedMutableField
import Vulnology.CWE.ReferenceFieldObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SharedMutableSource
open ReferenceFieldSource

def meaning (e : Observation) := PublicStaticFinalFieldReferencesMutableObject e.model

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := ReferenceFieldSource.inspect
  meaning := meaning
  decideMeaning e := decidable_of_iff ((e.visibility = some .publicAccess ∨ e.visibility = some .protectedAccess) ∧
    (e.field.isStatic = true ∧ e.field.isFinal = true) ∧ (e.present = true ∧ e.after ≠ e.before))
    (by unfold meaning PublicStaticFinalFieldReferencesMutableObject; rw [e.contents_iff]; rfl)

end CWE.SharedMutableSource
