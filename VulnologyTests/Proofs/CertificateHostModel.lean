import Vulnology.CWE.CertificateHostModel

namespace VulnologyTests.Proofs.CertificateHostModel

theorem case_297_to_295_refinement : (
open CWE in ∀ {Occurrence Certificate Host : Type} {m : CertificateHostValidation Occurrence Certificate Host} {occurrence}
    (h : ImproperCertificateHostValidation m occurrence),
  ImproperCertificateValidation m.validation occurrence
) :=
@CWE.improperCertificateHostValidation_implies_improperCertificateValidation

end VulnologyTests.Proofs.CertificateHostModel
