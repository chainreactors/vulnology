import Vulnology.CWE.CertificateValidationModel
import Vulnology.CWE.CertificateHost

/-! CWE-297, Variant. At actual communication with a certificate-presenting
host, the required association check is missing or incorrect. A valid chain for
another host remains distinct from association with this peer. -/
namespace CWE

variable {Occurrence : Type u} {Certificate : Type v} {Host : Type w}

abbrev ImproperCertificateHostValidation (m : CertificateHostValidation Occurrence Certificate Host)
    (occurrence : Occurrence) : Prop :=
  m.communicating occurrence ∧ ImproperCertificateValidation m.validation occurrence

theorem improperCertificateHostValidation_implies_improperCertificateValidation
    {m : CertificateHostValidation Occurrence Certificate Host} {occurrence}
    (h : ImproperCertificateHostValidation m occurrence) : ImproperCertificateValidation m.validation occurrence := h.2

end CWE
