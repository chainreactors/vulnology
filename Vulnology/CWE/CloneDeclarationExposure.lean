import Vulnology.CWE.CloneDeclaration
import Vulnology.CWE.ControlSphereModel

namespace CWE.CloneDeclaration

variable {M E S A R B : Type}

/-- Relate the capability delivered by the particular selected copy method to
a sphere. Its declaration alone cannot supply a grantee, resource or policy. -/
def exposure (d : CloneDeclaration M) (invoked : E → M)
    (through : E → M → S → A → R → B → Prop) (policy : ControlSphereExposure E S A R B) :
    ControlSphereExposure E S A R B where
  provided e s a r b := PublicCloneableMethodWithoutFinal d ∧ invoked e = d.method ∧ through e d.method s a r b ∧ policy.provided e s a r b
  intended := policy.intended

theorem to_exposure {d : CloneDeclaration M} {invoked : E → M} {through : E → M → S → A → R → B → Prop}
    {policy : ControlSphereExposure E S A R B} {e} (bad : PublicCloneableMethodWithoutFinal d)
    (actual : invoked e = d.method)
    (denied : ∃ s a r b, through e d.method s a r b ∧
      policy.provided e s a r b ∧ policy.intended e s a r b = some false) :
    ExposureOfResourceToWrongSphere (d.exposure invoked through policy) e := by
  obtain ⟨s,a,r,b,copy,provided,intent⟩ := denied
  exact actual_unintended_provision_is_668 (sphere := s) (actor := a) (resource := r) (behavior := b)
    ⟨bad,actual,copy,provided⟩ intent

end CWE.CloneDeclaration
