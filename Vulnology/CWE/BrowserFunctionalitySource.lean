import Vulnology.CWE.BrowserComponentObservation
import Vulnology.CWE.FunctionalitySourceSphere
import Vulnology.Theories.SourceInspectionRule

namespace CWE.BrowserFunctionality
open BrowserComponent

/-- The replay served a reviewed JavaScript asset for the selected component. -/
def policy (e : Evidence) : FunctionalityPolicy String String where
  executable part := part = e.asset
  intendedSource s part := if s = e.origin ∧ part = e.asset then some e.decision else none

def meaning (e : Evidence) := InclusionOfFunctionalityFromUntrustedControlSphere e.inclusion (policy e)

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := BrowserComponent.inspect .intendedSource
  meaning := meaning
  decideMeaning e := decidable_of_iff (e.realm.isSome = true ∧ e.decision = false) (by
    simp [meaning, InclusionOfFunctionalityFromUntrustedControlSphere, Evidence.inclusion, policy])

end CWE.BrowserFunctionality
