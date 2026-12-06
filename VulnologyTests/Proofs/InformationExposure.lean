import Vulnology.CWE.InformationExposure

namespace VulnologyTests.Proofs.InformationExposure

theorem case_209_to_200_same_content_and_actor : (
open CWE in ∀ {O F I A : Type} (m : InformationInsertion O F I) (obtain : O → F → A → I → Prop) (auth : A → I → Option Bool) (o : O),
   (∀ f i, m.content.SensitiveAt o f i → m.generatedError o f → ∃ a, obtain o f a i ∧ auth a i = some false) →
   SensitiveErrorMessage m o → ExposureOfSensitiveInformation ⟨m.content, obtain, auth⟩ o
) :=
open CWE in fun m obtain auth o access observed => InformationExposure.exposure_from_event (m := ⟨m.content, obtain, auth⟩) (event := m.generatedError) (o := o) access observed

theorem case_215_to_200_same_content_and_actor : (
open CWE in ∀ {O F I A : Type} (m : InformationInsertion O F I) (obtain : O → F → A → I → Prop) (auth : A → I → Option Bool) (o : O),
   (∀ f i, m.content.SensitiveAt o f i → m.insertedDebugCode o f → ∃ a, obtain o f a i ∧ auth a i = some false) →
   SensitiveInformationInDebuggingCode m o → ExposureOfSensitiveInformation ⟨m.content, obtain, auth⟩ o
) :=
open CWE in fun m obtain auth o access observed => InformationExposure.exposure_from_event (m := ⟨m.content, obtain, auth⟩) (event := m.insertedDebugCode) (o := o) access observed

end VulnologyTests.Proofs.InformationExposure
