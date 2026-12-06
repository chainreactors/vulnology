import Vulnology.CWE.CertificateValidationModel
import Vulnology.CWE.CertificateChain

/-! CWE-296, Base. Required following/checking of the actual issuer chain
does not correctly establish a complete path to an approved trusted anchor. -/
namespace CWE

variable {Occurrence : Type u} {Certificate : Type v}

abbrev ImproperCertificateTrustChain (m : CertificateChainValidation Occurrence Certificate)
    (occurrence : Occurrence) : Prop := ImproperCertificateValidation m.validation occurrence

theorem improperCertificateTrustChain_implies_improperCertificateValidation
    {m : CertificateChainValidation Occurrence Certificate} {occurrence}
    (h : ImproperCertificateTrustChain m occurrence) : ImproperCertificateValidation m.validation occurrence := h

end CWE
