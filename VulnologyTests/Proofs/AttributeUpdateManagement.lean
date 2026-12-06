import Vulnology.CWE.AttributeUpdateManagement

namespace VulnologyTests.Proofs.AttributeUpdateManagement

theorem case_915_to_913 : (
open CWE in ∀ {O F R : Type} {a : CodeResourceAccess R} {u : AttributeUpdate O F R} {managed : R → Prop} {o : O} {r : R} (bad : ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes a u o r) (management : ∀ f, u.specifies o f → u.binds o f r → managed r), ImproperControlOfDynamicallyManagedCodeResources a managed r
) :=
fun bad management => CWE.AttributeUpdate.to_managed bad management

end VulnologyTests.Proofs.AttributeUpdateManagement
