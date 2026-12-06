import Vulnology.CWE.CloneDeclarationExposure

namespace VulnologyTests.Proofs.CloneDeclarationExposure

theorem case_491_to_668 : (
open CWE in ∀ {M E S A R B : Type} {d : CloneDeclaration M} {invoked : E → M} {through : E → M → S → A → R → B → Prop} {policy : ControlSphereExposure E S A R B} {e}, PublicCloneableMethodWithoutFinal d → invoked e = d.method → (∃ s a r b, through e d.method s a r b ∧ policy.provided e s a r b ∧ policy.intended e s a r b = some false) → ExposureOfResourceToWrongSphere (d.exposure invoked through policy) e
) :=
@CWE.CloneDeclaration.to_exposure

end VulnologyTests.Proofs.CloneDeclarationExposure
