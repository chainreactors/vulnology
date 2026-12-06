import Vulnology.CWE.CertificateValidationModel

/-! Certificate association with the ACTUAL communicating peer. Approved
association may implement SANs, permitted wildcards, service identities or
pinning; successful signature/path checks do not imply peer association. -/
namespace CWE

structure CertificateHostValidation (Occurrence : Type u) (Certificate : Type v) (Host : Type w) where
  site : ValidationSite Occurrence
  certificate : Occurrence → Certificate
  host : Occurrence → Host
  communicating : Occurrence → Prop
  associated : Occurrence → Certificate → Host → Prop

variable {Occurrence : Type u} {Certificate : Type v} {Host : Type w}

abbrev CertificateHostValidation.validation
    (m : CertificateHostValidation Occurrence Certificate Host) : CertificateValidation Occurrence Certificate where
  site := m.site
  certificate := m.certificate
  valid := fun occurrence certificate => m.associated occurrence certificate (m.host occurrence)

end CWE
