import Vulnology.CWE.PersonalInformationMessage

namespace VulnologyTests.Proofs.PersonalInformationMessage

theorem case_359_consent_without_parent : (
open CWE CWE.DisclosureMessage CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∃ p : PersonalInformation Unit Nat Nat Nat, ExposureOfPrivatePersonalInformation (model true) p () ∧ ¬ ExposureOfSensitiveInformation (model true) ()
) :=
open CWE CWE.DisclosureMessage CWE.InformationExposureRuntime CWE.InformationExposureExamples in 
by let p : PersonalInformation Unit Nat Nat Nat := ⟨fun _ i who => i = 8421 ∧ who = 1, fun _ _ _ _ => some false⟩; exact ⟨p, consent_without_parent p (subject := 1) ⟨rfl, rfl⟩ rfl⟩

end VulnologyTests.Proofs.PersonalInformationMessage
