import Vulnology.CWE.CertificateRevocationModel
import Vulnology.Theories.EventOrder
import Vulnology.CWE.ContinuingRevocation

/-! CWE-370, Variant, Draft. A required revocation check for continued use of
this certificate after its initial check is absent. Lack of a later check is
not by itself evidence that a privileged action actually executed. -/
namespace CWE

abbrev MissingPostInitialRevocationCheck
    (m : ContinuingRevocation Occurrence Certificate Moment) (initial action : Occurrence) : Prop :=
  m.LaterApplies initial action ∧ m.revocation.site.check action = none

abbrev MissingRevocationCheckAfterRevocationExecution
    (m : ContinuingRevocation Occurrence Certificate Moment) (initial revoked action : Occurrence) : Prop :=
  MissingPostInitialRevocationCheck m initial action ∧ PostInitialRevocationExecution m initial revoked action

theorem performedPostInitialCheck_excludes_missingRevocationCheck
    {m : ContinuingRevocation Occurrence Certificate Moment} {initial action}
    (performed : ∃ decision, m.revocation.site.check action = some decision) :
    ¬ MissingPostInitialRevocationCheck m initial action := by
  rintro ⟨_, missing⟩
  rcases performed with ⟨decision, present⟩
  rw [missing] at present
  cases present

theorem missingPostInitialRevocationCheck_implies_improperRevocation
    {m : ContinuingRevocation Occurrence Certificate Moment} {initial action}
    (missing : MissingPostInitialRevocationCheck m initial action) :
    ImproperCertificateRevocation m.revocation action := by
  refine ⟨missing.1.2.1, ?_⟩
  change ¬ Decision.Correct (m.revocation.Acceptable action (m.revocation.certificate action))
    (m.revocation.site.check action)
  rw [missing.2]
  exact Decision.absent_not_correct _

end CWE
