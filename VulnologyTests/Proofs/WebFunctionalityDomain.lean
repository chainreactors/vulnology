import Vulnology.CWE.WebFunctionalityDomain

namespace VulnologyTests.Proofs.WebFunctionalityDomain

theorem case_830_isolated_realm : (
open CWE in ∀ {S C D : Type} {i : ComponentInclusion S C} {w : WebFunctionality S C D}, (¬ w.operatesIn i.supplier i.component w.productDomain) → ¬ InclusionOfWebFunctionalityFromUntrustedSource i w
) :=
fun h => CWE.WebFunctionality.isolated h

end VulnologyTests.Proofs.WebFunctionalityDomain
