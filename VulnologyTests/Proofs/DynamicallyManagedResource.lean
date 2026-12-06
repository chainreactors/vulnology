import Vulnology.CWE.DynamicallyManagedResource

namespace VulnologyTests.Proofs.DynamicallyManagedResource

theorem case_913_confined_access : (
open CWE in ∀ {R : Type} {a : CodeResourceAccess R} {managed : R → Prop} {r : R} (reads : a.read.effective r → a.read.intended r) (writes : a.write.effective r → a.write.intended r), ¬ ImproperControlOfDynamicallyManagedCodeResources a managed r
) :=
fun reads writes => CWE.CodeResourceAccess.confined reads writes

end VulnologyTests.Proofs.DynamicallyManagedResource
