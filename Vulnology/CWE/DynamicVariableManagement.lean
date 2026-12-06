import Vulnology.CWE.DynamicallyIdentifiedVariable
import Vulnology.CWE.DynamicallyManagedResource

namespace CWE.CodeResourceAccess

theorem variable_to_managed {a : CodeResourceAccess R} {identifies : N → R → Prop} {managed : R → Prop} {r : R}
    (bad : ImproperControlOfDynamicallyIdentifiedVariables a identifies r)
    (management : ∀ n, identifies n r → managed r) : ImproperControlOfDynamicallyManagedCodeResources a managed r := by
  obtain ⟨⟨n,selected⟩,access⟩ := bad
  exact ⟨management n selected,access⟩

end CWE.CodeResourceAccess
