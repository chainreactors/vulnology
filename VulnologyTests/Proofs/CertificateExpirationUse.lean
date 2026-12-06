import Vulnology.CWE.CertificateExpirationUse

namespace VulnologyTests.Proofs.CertificateExpirationUse

theorem case_298_to_672_incorrect_expiry_acceptance_before_recorded_use : (
open CWE CWE.CertificateExpiration in ∀ {Occurrence Certificate : Type} {check : CertificateExpiration Occurrence Certificate Nat}
      {occurrence : Occurrence} {usedAt : Nat} {observed : Option (UseReceipt Occurrence Certificate)},
    ImproperCertificateExpiration check occurrence →
    check.site.check occurrence = some true →
    check.now occurrence < usedAt →
    observed = some ⟨occurrence, check.certificate occurrence, usedAt⟩ →
    OperationAfterRelease (check.useHistory occurrence usedAt observed) (check.certificate occurrence) usedAt
) :=
@CWE.CertificateExpiration.acceptedExpiredCertificateUsedLater

end VulnologyTests.Proofs.CertificateExpirationUse
