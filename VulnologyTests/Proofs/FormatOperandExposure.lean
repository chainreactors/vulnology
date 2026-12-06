import Vulnology.CWE.FormatOperandExposure

namespace VulnologyTests.Proofs.FormatOperandExposure

theorem case_134_to_668 : (
open CWE CWE.FormatOperand in ∀ {Q F A E R S G Actor Res B : Type} {m : FormatOperand Q F A E R S} {q} {policy : ControlSphereExposure Q G Actor Res B} {through : Q → Binding F A S → G → Actor → Res → B → Prop}, UseOfExternallyControlledFormatString m q → (∀ op, m.used q op → m.external q op.source → ∃ g a r b, through q op g a r b ∧ policy.provided q g a r b ∧ policy.intended q g a r b = some false) → ExposureOfResourceToWrongSphere (m.provision policy through) q
) :=
@CWE.FormatOperand.to_exposure

end VulnologyTests.Proofs.FormatOperandExposure
