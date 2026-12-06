import Vulnology.CWE.DynamicVariableManagement

namespace VulnologyTests.Proofs.DynamicVariableManagement

theorem case_914_to_913 : (
open CWE in ∀ {N R : Type} {a : CodeResourceAccess R} {identifies : N → R → Prop} {managed : R → Prop} {r : R} (bad : ImproperControlOfDynamicallyIdentifiedVariables a identifies r) (management : ∀ n, identifies n r → managed r), ImproperControlOfDynamicallyManagedCodeResources a managed r
) :=
fun bad management => CWE.CodeResourceAccess.variable_to_managed bad management

end VulnologyTests.Proofs.DynamicVariableManagement
