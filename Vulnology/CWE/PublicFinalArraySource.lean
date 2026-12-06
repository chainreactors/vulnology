import Vulnology.CWE.PublicFinalArray
import Vulnology.CWE.ReferenceFieldObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PublicArraySource
open ReferenceFieldSource

def meaning (e : Observation) := ArrayDeclaredPublicFinalAndStatic e.model

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := ReferenceFieldSource.inspect
  meaning := meaning
  decideMeaning e := inferInstanceAs (Decidable (e.visibility = some .publicAccess ∧
    (e.field.isStatic = true ∧ e.field.isFinal = true) ∧ e.array = true))

/-- The extended description also distinguishes writable elements from a final binding. -/
def changed (e : Observation) := meaning e ∧ ∃ o, e.model.referent = some o ∧ e.model.change o

def contentsRule : SourceInspection.Rule Report Review Error Observation where
  inspect := ReferenceFieldSource.inspect
  meaning := changed
  decideMeaning e := by
    letI : Decidable (meaning e) := rule.decideMeaning e
    exact decidable_of_iff (meaning e ∧ e.present = true ∧ e.after ≠ e.before)
      (by unfold changed; rw [e.contents_iff])

end CWE.PublicArraySource
