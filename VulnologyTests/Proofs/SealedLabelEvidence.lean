import Vulnology.CWE.SealedLabelEvidence

namespace VulnologyTests.Proofs.SealedLabelEvidence

theorem case_326_compatible_deployments : (
open CWE in ∀ (e : SealedLabel.Evidence) (d : SealedLabel.Deployment), e.compatible d → (e.test = true ↔ InadequateEncryptionStrength d.model ())
) :=
CWE.SealedLabel.Evidence.agrees

theorem case_326_adjudicated_source : (
open CWE in ∀ (e : SealedLabel.Evidence), e.test = true ↔ e.violation
) :=
CWE.SealedLabel.Evidence.correct

end VulnologyTests.Proofs.SealedLabelEvidence
