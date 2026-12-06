import Vulnology.CWE.EjbDeployment
import Vulnology.Mod.PrivilegeAssignment
import Vulnology.CWE.ControlSphereModel

namespace CWE.EJBDeployment

def PublishedMethod.exposure (e : PublishedMethod) (provided : Bool) (intended : Option Bool) :
    ControlSphereExposure Unit View Unit Method Effect where
  provided _ sphere _ resource action := EntityBeanDeclaredRemote e ∧ sphere = e.method.view ∧
    resource = e.method ∧ action = e.effect ∧ provided = true
  intended _ _ _ _ _ := intended

theorem to_668 (e : PublishedMethod) (bad : EntityBeanDeclaredRemote e) (provided : Bool) (intended : Option Bool)
    (available : provided = true) (denied : intended = some false) :
    ExposureOfResourceToWrongSphere (e.exposure provided intended) () :=
  ⟨e.method.view, (), e.method, e.effect, ⟨bad,rfl,rfl,rfl,available⟩,denied⟩

def card : Method := ⟨"Card",.Remote,"caption",[]⟩
def accessor : PublishedMethod := ⟨card,true,true,.readsData⟩

theorem intended_remote_surface :
    EntityBeanDeclaredRemote accessor ∧ ¬ ExposureOfResourceToWrongSphere (accessor.exposure true (some true)) () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,_,denied⟩
  cases denied

def Rights.assignment (r : Rights) (installed effective : Bool) : PrivilegeAssignment Unit Method Method where
  occurred _ := installed = true
  management := ⟨.assign, fun _ => r.declared = true,
    fun _ m => m = r.method ∧ r.intended = true, fun _ m => m = r.method ∧ r.granted = true,
    fun rights actor m => rights actor m ∧ effective = true⟩

theorem to_266 (r : Rights) (bad : WeakEJBMethodPermissions r) (installed effective : Bool)
    (occurred : installed = true) (reachable : effective = true) :
    IncorrectPrivilegeAssignment (r.assignment installed effective) () := by
  refine ⟨occurred,rfl,excessPrivilege_implies_improperPrivilegeManagement (capability := r.method)
    bad.1 ⟨⟨rfl,bad.2.1⟩,reachable⟩ ?_⟩
  intro expected
  have both : r.intended = true := expected.1.2
  rw [bad.2.2] at both
  cases both

def excess : Rights := ⟨card,true,true,false⟩

theorem unapplied_descriptor :
    WeakEJBMethodPermissions excess ∧ ¬ IncorrectPrivilegeAssignment (excess.assignment false true) () :=
  ⟨by decide, fun h => Bool.noConfusion h.1⟩

end CWE.EJBDeployment
