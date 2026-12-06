import Vulnology.CWE.CertificateValidationModel
import Vulnology.CWE.CertificateExpiration

/-! CWE-298, Variant. A required expiration check on this certificate is
absent or incorrect for the actual approved current time and expiry boundary. -/
namespace CWE

variable {Occurrence : Type u} {Certificate : Type v} {Time : Type w}

abbrev ImproperCertificateExpiration [LE Time]
    (m : CertificateExpiration Occurrence Certificate Time) (occurrence : Occurrence) : Prop :=
  ImproperCertificateValidation m.validation occurrence

theorem improperCertificateExpiration_implies_improperCertificateValidation [LE Time]
    {m : CertificateExpiration Occurrence Certificate Time} {occurrence}
    (h : ImproperCertificateExpiration m occurrence) : ImproperCertificateValidation m.validation occurrence := h

end CWE
