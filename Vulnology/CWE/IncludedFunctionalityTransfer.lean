import Vulnology.CWE.FunctionalitySourceSphere
import Vulnology.CWE.SphereTransfer

namespace CWE.FunctionalityPolicy

theorem to_transfer {i : ComponentInclusion S C} {p : FunctionalityPolicy S C} {t : SphereTransfer G S C B}
    {domain : S → G} {action : B} (bad : InclusionOfFunctionalityFromUntrustedControlSphere i p)
    (origin : t.origin = domain i.supplier) (distinct : domain i.supplier ≠ t.destination)
    (product : t.product = t.destination) (crossed : i.included → t.crossed i.component)
    (prior : ¬ t.control.provided false t.destination i.supplier i.component action)
    (granted : i.included → p.executable i.component → t.control.provided true t.destination i.supplier i.component action)
    (intent : p.intendedSource i.supplier i.component = some false →
      t.control.intended true t.destination i.supplier i.component action = some false) :
    IncorrectResourceTransferBetweenSpheres t := by
  obtain ⟨included,executable,outside⟩ := bad
  exact ⟨⟨origin ▸ distinct, Or.inr product⟩,t.destination,i.supplier,i.component,action,
    crossed included,prior,granted included executable,intent outside⟩

end CWE.FunctionalityPolicy
