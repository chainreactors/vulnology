import Vulnology.CWE.DisclosureCondition

namespace CWE

structure PersonalInformation (O I R Person : Type) where
  privateAbout : O → I → Person → Prop
  implicitConsent : O → Person → R → I → Option Bool

/-- The subject of the private information and the recipient can be different
people. Each arm requires evidence of a negative decision for the same access. -/
def ExposureOfPrivatePersonalInformation (m : InformationExposure O A I R)
    (privacy : PersonalInformation O I R Person) (o : O) : Prop :=
  m.DisclosesWhere o fun actor info auth => ∃ subject, privacy.privateAbout o info subject ∧
    (auth = some false ∨ privacy.implicitConsent o subject actor info = some false)

namespace PersonalInformation

theorem exposure_of_consent_denial_unauthorized {m : InformationExposure O A I R}
    {privacy : PersonalInformation O I R Person} {o}
    (bad : ExposureOfPrivatePersonalInformation m privacy o)
    (policy : ∀ subject actor info, privacy.privateAbout o info subject →
      privacy.implicitConsent o subject actor info = some false → m.authorization actor info = some false) :
    ExposureOfSensitiveInformation m o := by
  apply InformationExposure.exposure_of_denial bad
  rintro actor info ⟨subject, about, reason⟩
  exact reason.elim id (policy subject actor info about)

end PersonalInformation
end CWE
