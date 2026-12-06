import Vulnology.CWE.WebFunctionalityDomain
import Vulnology.CWE.FunctionalitySourceSphere

namespace CWE.WebFunctionality

theorem to_inclusion {i : ComponentInclusion S C} {w : WebFunctionality S C D} {p : FunctionalityPolicy S C}
    (bad : InclusionOfWebFunctionalityFromUntrustedSource i w)
    (executable : w.operatesIn i.supplier i.component w.productDomain → p.executable i.component)
    (outside : w.sourceDomain i.supplier ≠ w.productDomain → w.trusted i.supplier i.component = some false →
      p.intendedSource i.supplier i.component = some false) : InclusionOfFunctionalityFromUntrustedControlSphere i p :=
  ⟨bad.1,executable bad.2.2.1,outside bad.2.1 bad.2.2.2⟩

end CWE.WebFunctionality
