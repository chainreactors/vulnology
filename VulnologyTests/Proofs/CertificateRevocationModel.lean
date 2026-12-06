import Vulnology.CWE.CertificateRevocationModel

namespace VulnologyTests.Proofs.CertificateRevocationModel

theorem case_299_to_295_refinement : (
open CWE in ∀ {Occurrence Certificate : Type} {m : CertificateRevocation Occurrence Certificate} {occurrence}
    (h : ImproperCertificateRevocation m occurrence),
  ImproperCertificateValidation m.validation occurrence
) :=
@CWE.improperCertificateRevocation_implies_improperCertificateValidation

end VulnologyTests.Proofs.CertificateRevocationModel
