import Vulnology.CWE.CertificateValidationModel

/-! A followed issuer path, not an unordered bag of certificates. Every
non-root certificate must be non-self-signed and verified under its NEXT issuer;
each issuer must satisfy approved CA/extension constraints. Only the terminal
certificate can be a trusted anchor. Anchor trust includes current authorization
and compromise status, independently of self-signature and local installation. -/
namespace CWE

structure CertificateTrust (Occurrence : Type u) (Certificate : Type v) where
  signedBy : Occurrence → Certificate → Certificate → Prop
  selfSigned : Occurrence → Certificate → Prop
  issuerEligible : Occurrence → Certificate → Prop
  rootTrusted : Occurrence → Certificate → Prop

variable {Occurrence : Type u} {Certificate : Type v}

def CertificateTrust.ValidPath (m : CertificateTrust Occurrence Certificate)
    (occurrence : Occurrence) (certificate : Certificate) : List Certificate → Prop
  | [] => m.rootTrusted occurrence certificate
  | issuer :: rest => ¬ m.selfSigned occurrence certificate ∧
      m.signedBy occurrence certificate issuer ∧ m.issuerEligible occurrence issuer ∧
        m.ValidPath occurrence issuer rest

structure CertificateChainValidation (Occurrence : Type u) (Certificate : Type v) where
  site : ValidationSite Occurrence
  leaf : Occurrence → Certificate
  issuers : Occurrence → List Certificate
  trust : CertificateTrust Occurrence Certificate

abbrev CertificateChainValidation.validation
    (m : CertificateChainValidation Occurrence Certificate) : CertificateValidation Occurrence Certificate where
  site := m.site
  certificate := m.leaf
  valid := fun occurrence certificate => m.trust.ValidPath occurrence certificate (m.issuers occurrence)

end CWE
