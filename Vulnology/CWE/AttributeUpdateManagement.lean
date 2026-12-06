import Vulnology.CWE.ObjectAttributeUpdate
import Vulnology.CWE.DynamicallyManagedResource

namespace CWE.AttributeUpdate

theorem to_managed {a : CodeResourceAccess R} {u : AttributeUpdate O F R} {managed : R → Prop} {o : O} {r : R}
    (bad : ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes a u o r)
    (management : ∀ f, u.specifies o f → u.binds o f r → managed r) :
    ImproperControlOfDynamicallyManagedCodeResources a managed r := by
  obtain ⟨_,⟨f,_,specified,_,_,target⟩,write⟩ := bad
  exact ⟨management f specified target,Or.inr write⟩

end CWE.AttributeUpdate
