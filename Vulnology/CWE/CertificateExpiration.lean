import Vulnology.CWE.CertificateValidationModel

/-! Expiration is checked against the actual reference time at this occurrence,
not acquisition time or a caller-supplied clock. The ordered time domain is
generic; the concrete protocol uses inclusive notAfter, as in X.509 validity. -/
namespace CWE

structure CertificateExpiration (Occurrence : Type u) (Certificate : Type v) (Time : Type w) where
  site : ValidationSite Occurrence
  certificate : Occurrence → Certificate
  now : Occurrence → Time
  notAfter : Occurrence → Certificate → Time

variable {Occurrence : Type u} {Certificate : Type v} {Time : Type w}

abbrev CertificateExpiration.validation [LE Time]
    (m : CertificateExpiration Occurrence Certificate Time) : CertificateValidation Occurrence Certificate where
  site := m.site
  certificate := m.certificate
  valid := fun occurrence certificate => m.now occurrence ≤ m.notAfter occurrence certificate

end CWE
