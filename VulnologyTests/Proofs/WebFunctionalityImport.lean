import Vulnology.CWE.WebFunctionalityImport

namespace VulnologyTests.Proofs.WebFunctionalityImport

theorem case_830_to_829 : (
open CWE in ∀ {S C D : Type} {i : ComponentInclusion S C} {w : WebFunctionality S C D} {p : FunctionalityPolicy S C}, InclusionOfWebFunctionalityFromUntrustedSource i w → (w.operatesIn i.supplier i.component w.productDomain → p.executable i.component) → (w.sourceDomain i.supplier ≠ w.productDomain → w.trusted i.supplier i.component = some false → p.intendedSource i.supplier i.component = some false) → InclusionOfFunctionalityFromUntrustedControlSphere i p
) :=
fun bad exec outside => CWE.WebFunctionality.to_inclusion bad exec outside

end VulnologyTests.Proofs.WebFunctionalityImport
