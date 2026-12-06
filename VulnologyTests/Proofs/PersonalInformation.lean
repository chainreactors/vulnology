import Vulnology.CWE.PersonalInformation

namespace VulnologyTests.Proofs.PersonalInformation

theorem case_359_consent_policy_parent : (
open CWE in ∀ {O A I R P : Type} {m : InformationExposure O A I R} {p : PersonalInformation O I R P} {o}, ExposureOfPrivatePersonalInformation m p o → (∀ s r i, p.privateAbout o i s → p.implicitConsent o s r i = some false → m.authorization r i = some false) → ExposureOfSensitiveInformation m o
) :=
CWE.PersonalInformation.exposure_of_consent_denial_unauthorized

end VulnologyTests.Proofs.PersonalInformation
