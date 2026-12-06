import Vulnology.CWE.CertificateExpirationModel

namespace VulnologyTests.Proofs.CertificateExpirationModel

theorem case_298_to_295_refinement : (
open CWE in ∀ {Occurrence Certificate Time : Type} [LE Time]
    {m : CertificateExpiration Occurrence Certificate Time} {occurrence}
    (h : ImproperCertificateExpiration m occurrence),
  ImproperCertificateValidation m.validation occurrence
) :=
@CWE.improperCertificateExpiration_implies_improperCertificateValidation

end VulnologyTests.Proofs.CertificateExpirationModel
