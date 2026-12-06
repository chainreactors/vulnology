import Vulnology.CWE.IncludedFunctionalityTransfer

namespace VulnologyTests.Proofs.IncludedFunctionalityTransfer

theorem case_829_to_669 : (
open CWE in ∀ {S C G B : Type} {i : ComponentInclusion S C} {p : FunctionalityPolicy S C} {t : SphereTransfer G S C B} (domain : S → G) (action : B), InclusionOfFunctionalityFromUntrustedControlSphere i p → t.origin = domain i.supplier → domain i.supplier ≠ t.destination → t.product = t.destination → (i.included → t.crossed i.component) → (¬ t.control.provided false t.destination i.supplier i.component action) → (i.included → p.executable i.component → t.control.provided true t.destination i.supplier i.component action) → (p.intendedSource i.supplier i.component = some false → t.control.intended true t.destination i.supplier i.component action = some false) → IncorrectResourceTransferBetweenSpheres t
) :=
fun domain action bad origin distinct product crossed prior granted intent => CWE.FunctionalityPolicy.to_transfer (domain := domain) (action := action) bad origin distinct product crossed prior granted intent

end VulnologyTests.Proofs.IncludedFunctionalityTransfer
