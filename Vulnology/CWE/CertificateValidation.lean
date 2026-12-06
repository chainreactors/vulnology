import Vulnology.CWE.ValidationSite

/-! Validation of the SAME certificate presented at an actual occurrence.
The host independently binds the certificate and its reference validity,
including the approved policy, target, version and verification context. -/
namespace CWE

structure CertificateValidation (Occurrence : Type u) (Certificate : Type v) where
  site : ValidationSite Occurrence
  certificate : Occurrence → Certificate
  valid : Occurrence → Certificate → Prop

variable {Occurrence : Type u} {Certificate : Type v}

abbrev CertificateValidation.validation
    (m : CertificateValidation Occurrence Certificate) : InputValidation Occurrence where
  site := m.site
  property := fun occurrence => m.valid occurrence (m.certificate occurrence)

end CWE
