import Vulnology.CWE.NamespaceAccessObservation
import Vulnology.CWE.DynamicallyIdentifiedVariable
import Vulnology.Theories.SourceInspectionRule

namespace CWE.NamespaceVariable
open NamespaceAccess

def identifies (e : Observation) (name resource : String) : Prop :=
  e.owner = .module ∧ e.dynamic = true ∧ name = e.target ∧ resource = name

def meaning (e : Observation) := ImproperControlOfDynamicallyIdentifiedVariables e.access (identifies e) e.target

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := observe
  meaning := meaning
  decideMeaning e := decidable_of_iff (e.owner = .module ∧ e.dynamic = true ∧
    e.live = true ∧ e.permitted = false ∧ e.touched = true)
    (by simp [meaning,ImproperControlOfDynamicallyIdentifiedVariables,identifies,e.unrestricted_iff,and_assoc])

end CWE.NamespaceVariable
