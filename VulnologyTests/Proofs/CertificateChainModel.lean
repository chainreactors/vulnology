import Vulnology.CWE.CertificateChainModel

namespace VulnologyTests.Proofs.CertificateChainModel

theorem case_296_to_295_refinement : (
open CWE in ∀ {Occurrence Certificate : Type} {m : CertificateChainValidation Occurrence Certificate} {occurrence}
    (h : ImproperCertificateTrustChain m occurrence),
  ImproperCertificateValidation m.validation occurrence
) :=
@CWE.improperCertificateTrustChain_implies_improperCertificateValidation

end VulnologyTests.Proofs.CertificateChainModel
