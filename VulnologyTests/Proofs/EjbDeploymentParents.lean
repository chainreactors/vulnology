import Vulnology.CWE.EjbDeploymentParents

namespace VulnologyTests.Proofs.EjbDeploymentParents

theorem case_8_to_668 : (
open CWE CWE.EJBDeployment in ∀ e : PublishedMethod, EntityBeanDeclaredRemote e → ∀ (provided : Bool) (intended : Option Bool), provided = true → intended = some false → ExposureOfResourceToWrongSphere (e.exposure provided intended) ()
) :=
CWE.EJBDeployment.to_668

theorem case_8_intended_remote : (
open CWE CWE.EJBDeployment in EntityBeanDeclaredRemote accessor ∧ ¬ ExposureOfResourceToWrongSphere (accessor.exposure true (some true)) ()
) :=
CWE.EJBDeployment.intended_remote_surface

theorem case_9_to_266 : (
open CWE CWE.EJBDeployment in ∀ r : Rights, WeakEJBMethodPermissions r → ∀ installed effective : Bool, installed = true → effective = true → IncorrectPrivilegeAssignment (r.assignment installed effective) ()
) :=
CWE.EJBDeployment.to_266

theorem case_9_uninstalled : (
open CWE CWE.EJBDeployment in WeakEJBMethodPermissions excess ∧ ¬ IncorrectPrivilegeAssignment (excess.assignment false true) ()
) :=
CWE.EJBDeployment.unapplied_descriptor

end VulnologyTests.Proofs.EjbDeploymentParents
