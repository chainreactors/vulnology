import Vulnology.CWE.CertificateValidationModel
import Vulnology.CWE.CertificateRevocation

/-! CWE-299, Base. The required revocation-status check for the same
certificate/context is not performed or disagrees with the approved reference. -/
namespace CWE

variable {Occurrence : Type u} {Certificate : Type v}

abbrev ImproperCertificateRevocation (m : CertificateRevocation Occurrence Certificate)
    (occurrence : Occurrence) : Prop := ImproperCertificateValidation m.validation occurrence

theorem improperCertificateRevocation_implies_improperCertificateValidation
    {m : CertificateRevocation Occurrence Certificate} {occurrence}
    (h : ImproperCertificateRevocation m occurrence) : ImproperCertificateValidation m.validation occurrence := h

end CWE
