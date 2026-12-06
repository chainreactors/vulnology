import Vulnology.CWE.EjbDeployment

namespace VulnologyTests.Proofs.EjbDeployment

theorem case_8_data_interface : (
open CWE CWE.EJBDeployment in ∀ e : PublishedMethod, EntityBeanDeclaredRemote e ↔ e.entityBean = true ∧ e.method.view = .Remote ∧ e.interfaceDeclared = true ∧ e.effect ≠ .business
) :=
fun _ => Iff.rfl

theorem case_9_excess_rights : (
open CWE CWE.EJBDeployment in ∀ e : Rights, WeakEJBMethodPermissions e ↔ e.declared = true ∧ e.granted = true ∧ e.intended = false
) :=
fun _ => Iff.rfl

theorem case_9_allowed_callers : (
open CWE CWE.EJBDeployment in ∀ m : Method, ¬ WeakEJBMethodPermissions ⟨m,true,true,true⟩
) :=
fun _ h => Bool.noConfusion h.2.2

end VulnologyTests.Proofs.EjbDeployment
