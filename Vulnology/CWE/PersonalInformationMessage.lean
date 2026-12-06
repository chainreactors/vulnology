import Vulnology.CWE.PersonalInformation
import Vulnology.CWE.DisclosureMessage

namespace CWE.DisclosureMessage

theorem personal_iff (allow : Bool) (privacy : PersonalInformation Unit Nat Nat Person) :
    ExposureOfPrivatePersonalInformation (model allow) privacy () ↔
      ∃ subject, privacy.privateAbout () 8421 subject ∧
        (allow = false ∨ privacy.implicitConsent () subject 7 8421 = some false) := by
  unfold ExposureOfPrivatePersonalInformation
  simp only [disclosure_iff, Option.some.injEq]

theorem consent_without_parent (privacy : PersonalInformation Unit Nat Nat Person) {subject}
    (about : privacy.privateAbout () 8421 subject)
    (withheld : privacy.implicitConsent () subject 7 8421 = some false) :
    ExposureOfPrivatePersonalInformation (model true) privacy () ∧
      ¬ ExposureOfSensitiveInformation (model true) () :=
  ⟨(personal_iff true privacy).mpr ⟨subject, about, Or.inr withheld⟩, authorized_excludes_parent⟩

end CWE.DisclosureMessage
