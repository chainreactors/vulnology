import Vulnology.CWE.ClassInformationTransfers

namespace VulnologyTests.Proofs.ClassInformationTransfers

theorem case_498_to_668 : (
open CWE CWE.ClassInformation in ∀ {E C I S A : Type} {m : ClassInformation E C I} {e c} {p : ControlSphereExposure E S A I Transfer} {through : E → C → Transfer → S → A → I → Prop}, CloneableClassContainingSensitiveInformation m e c → (∃ i s a, m.content.SensitiveAt e c i ∧ through e c .cloning s a i ∧ p.provided e s a i .cloning ∧ p.intended e s a i .cloning = some false) → ExposureOfResourceToWrongSphere (m.exposure .cloning c through p) e
) :=
by intro E C I S A m e c p through bad denied; exact CWE.ClassInformation.to_exposure bad denied

theorem case_499_to_668 : (
open CWE CWE.ClassInformation in ∀ {E C I S A : Type} {m : ClassInformation E C I} {e c} {p : ControlSphereExposure E S A I Transfer} {through : E → C → Transfer → S → A → I → Prop}, SerializableClassContainingSensitiveData m e c → (∃ i s a, m.content.SensitiveAt e c i ∧ through e c .serialization s a i ∧ p.provided e s a i .serialization ∧ p.intended e s a i .serialization = some false) → ExposureOfResourceToWrongSphere (m.exposure .serialization c through p) e
) :=
by intro E C I S A m e c p through bad denied; exact CWE.ClassInformation.to_exposure bad denied

end VulnologyTests.Proofs.ClassInformationTransfers
