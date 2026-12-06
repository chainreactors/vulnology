import Vulnology.CWE.InformationTransferModel

namespace VulnologyTests.Proofs.InformationTransferModel

theorem case_201_to_200_delivered_artifact : (
open CWE in ∀ {O F I A : Type} (m : SentInformation O F I A) (o : O),
 SensitiveInformationInSentData m o → ExposureOfSensitiveInformation
 ⟨m.content, fun t f a i => m.transmitted t f a ∧ m.content.contains f i, m.authorization⟩ o
) :=
fun m o ⟨f, i, a, content, sent, denied⟩ => ⟨f, i, a, content, ⟨sent, content.2.2.1⟩, denied⟩

theorem case_213_to_200_stakeholder_authorization : (
open CWE in ∀ {O F I A : Type} (m : PolicyInformationExposure O F I A) (auth : A → I → Option Bool) (o : O),
 (∀ f i a, m.content.SensitiveAt o f i → m.intendedFunctionality o f a i → m.developerAuthorization a i = some true →
  m.available o f a i → auth a i = some false) →
 ExposureDueToIncompatiblePolicies m o → ExposureOfSensitiveInformation ⟨m.content, m.available, auth⟩ o
) :=
fun _ _ _ denied ⟨f, i, a, content, intended, approved, available⟩ =>
 ⟨f, i, a, content, available, denied f i a content intended approved available⟩

end VulnologyTests.Proofs.InformationTransferModel
