import Vulnology.CWE.ContinuingRevocationModel

namespace VulnologyTests.Proofs.ContinuingRevocationModel

theorem case_370_to_299_refinement : (
open CWE in ∀ {Occurrence Certificate Moment : Type} {m : ContinuingRevocation Occurrence Certificate Moment} {initial action}
    (missing : MissingPostInitialRevocationCheck m initial action),
  ImproperCertificateRevocation m.revocation action
) :=
@CWE.missingPostInitialRevocationCheck_implies_improperRevocation

end VulnologyTests.Proofs.ContinuingRevocationModel
