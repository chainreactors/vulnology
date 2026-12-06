import Vulnology.CWE.CertificateExpirationModel
import Vulnology.CWE.CWE672OperationAfterRelease

namespace CWE.CertificateExpiration

structure UseReceipt (Occurrence Certificate : Type) where
  occurrence : Occurrence
  certificate : Certificate
  moment : Nat
  deriving DecidableEq

def useHistory (check : CertificateExpiration Occurrence Certificate Nat) (occurrence : Occurrence)
    (usedAt : Nat) (observed : Option (UseReceipt Occurrence Certificate)) : ResourceHistory Certificate Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  inScope certificate moment := check.site.inScope occurrence ∧ certificate = check.certificate occurrence ∧ moment = usedAt
  acquired _ _ := False
  lifetimeEnded _ _ := False
  released _ _ := False
  expired certificate moment := moment = check.notAfter occurrence certificate + 1
  revoked _ _ := False
  operates certificate moment := observed = some ⟨occurrence, certificate, moment⟩

theorem acceptedExpiredCertificateUsedLater :
    ∀ {Occurrence Certificate : Type} {check : CertificateExpiration Occurrence Certificate Nat}
      {occurrence : Occurrence} {usedAt : Nat} {observed : Option (UseReceipt Occurrence Certificate)},
    ImproperCertificateExpiration check occurrence →
    check.site.check occurrence = some true →
    check.now occurrence < usedAt →
    observed = some ⟨occurrence, check.certificate occurrence, usedAt⟩ →
    OperationAfterRelease (check.useHistory occurrence usedAt observed) (check.certificate occurrence) usedAt := by
  intro Occurrence Certificate check occurrence usedAt observed defect accepted later use
  have past : ¬ check.now occurrence ≤ check.notAfter occurrence (check.certificate occurrence) := by
    intro valid
    apply defect.2
    exact ⟨true, accepted, fun _ => valid, fun _ => rfl⟩
  refine ⟨⟨defect.1.1, rfl, rfl⟩, use, check.notAfter occurrence (check.certificate occurrence) + 1, ?_, Or.inr (Or.inl rfl)⟩
  change check.notAfter occurrence (check.certificate occurrence) + 1 < usedAt
  omega

theorem noRecordedUse {check : CertificateExpiration O C Nat} {occurrence : O} {usedAt : Nat}
    {observed : Option (UseReceipt O C)} (absent : observed ≠ some ⟨occurrence, check.certificate occurrence, usedAt⟩) :
    ¬ OperationAfterRelease (check.useHistory occurrence usedAt observed) (check.certificate occurrence) usedAt :=
  fun after => absent after.2.1

theorem useWithinValidity {check : CertificateExpiration O C Nat} {occurrence : O} {usedAt : Nat}
    {observed : Option (UseReceipt O C)} (valid : usedAt ≤ check.notAfter occurrence (check.certificate occurrence)) :
    ¬ OperationAfterRelease (check.useHistory occurrence usedAt observed) (check.certificate occurrence) usedAt := by
  rintro ⟨_, _, expiredAt, prior, invalid⟩
  rcases invalid with impossible | expiration | impossible
  · exact impossible
  · change expiredAt = check.notAfter occurrence (check.certificate occurrence) + 1 at expiration
    change expiredAt < usedAt at prior
    omega
  · exact impossible

end CWE.CertificateExpiration
