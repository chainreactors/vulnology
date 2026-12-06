import Vulnology.CWE.ComponentInclusion

namespace CWE

structure WebFunctionality (Supplier Component Domain : Type) where
  productDomain : Domain
  sourceDomain : Supplier → Domain
  operatesIn : Supplier → Component → Domain → Prop
  trusted : Supplier → Component → Option Bool

/-- Compare the actual supplying domain with the product domain. Operating
in the latter is the exposure described by CWE-830; total control is a
possible consequence and requires separate capability evidence. -/
def InclusionOfWebFunctionalityFromUntrustedSource (i : ComponentInclusion S C)
    (w : WebFunctionality S C D) : Prop :=
  i.included ∧ w.sourceDomain i.supplier ≠ w.productDomain ∧
    w.operatesIn i.supplier i.component w.productDomain ∧ w.trusted i.supplier i.component = some false

theorem WebFunctionality.isolated {i : ComponentInclusion S C} {w : WebFunctionality S C D}
    (isolated : ¬ w.operatesIn i.supplier i.component w.productDomain) :
    ¬ InclusionOfWebFunctionalityFromUntrustedSource i w := fun h => isolated h.2.2.1

end CWE
