import Vulnology.CWE.BrowserComponentObservation
import Vulnology.CWE.WebFunctionalityDomain
import Vulnology.Theories.SourceInspectionRule

namespace CWE.BrowserDomain
open BrowserComponent

def web (e : Evidence) : WebFunctionality String String String where
  productDomain := product
  sourceDomain := id
  operatesIn s part domain := s = e.origin ∧ part = e.asset ∧ e.realm = some domain
  trusted s part := if s = e.origin ∧ part = e.asset then some e.decision else none

def meaning (e : Evidence) := InclusionOfWebFunctionalityFromUntrustedSource e.inclusion (web e)

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := BrowserComponent.inspect .trustedSupplier
  meaning := meaning
  decideMeaning e := decidable_of_iff (e.realm.isSome = true ∧ e.origin ≠ product ∧
    e.realm = some product ∧ e.decision = false) (by
    simp [meaning, InclusionOfWebFunctionalityFromUntrustedSource, Evidence.inclusion, web])

end CWE.BrowserDomain
