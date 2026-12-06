import Vulnology.CWE.ValidationSite
import Vulnology.CWE.CertificateValidation

/-! CWE-295, Base. A required check of a presented certificate is absent or
disagrees with independently approved certificate validity. Incorrect rejection
is a validation defect, but does not itself establish unsafe communication. -/
namespace CWE

variable {Occurrence : Type u} {Certificate : Type v}

abbrev ImproperCertificateValidation (m : CertificateValidation Occurrence Certificate)
    (occurrence : Occurrence) : Prop :=
  m.validation.Applies occurrence ∧ ¬ m.validation.Correct occurrence

theorem correctCertificateValidation_excludes_improperCertificateValidation
    {m : CertificateValidation Occurrence Certificate} {occurrence}
    (correct : m.validation.Correct occurrence) : ¬ ImproperCertificateValidation m occurrence :=
  fun h => h.2 correct

end CWE
