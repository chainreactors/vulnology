import Vulnology.CWE.FunctionalitySourceSphere

namespace VulnologyTests.Proofs.FunctionalitySourceSphere

theorem case_829_approved_source : (
open CWE in ∀ {S C : Type} {i : ComponentInclusion S C} {p : FunctionalityPolicy S C}, p.intendedSource i.supplier i.component = some true → ¬ InclusionOfFunctionalityFromUntrustedControlSphere i p
) :=
fun h => CWE.FunctionalityPolicy.approved h

end VulnologyTests.Proofs.FunctionalitySourceSphere
