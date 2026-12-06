import Vulnology.CWE.CertificateRevocationModel
import Vulnology.Theories.EventOrder

/-! Revocation checking over continued use of the SAME certificate.
A defect (missing later required check) and its possible privileged execution
consequence are separate propositions. Event order and continuation links are
approved execution facts, not inferred from the ordering of log records. -/
namespace CWE

structure ContinuingRevocation (Occurrence : Type u) (Certificate : Type v) (Moment : Type w)
    extends EventOrder.Strict Moment where
  revocation : CertificateRevocation Occurrence Certificate
  moment : Occurrence → Moment
  initial : Occurrence → Prop
  continues : Occurrence → Occurrence → Prop
  privileged : Occurrence → Prop
  executed : Occurrence → Prop

abbrev ContinuingRevocation.InitiallyChecked
    (m : ContinuingRevocation Occurrence Certificate Moment) (initial : Occurrence) : Prop :=
  m.initial initial ∧ m.revocation.site.inScope initial ∧ m.revocation.site.received initial ∧
    ∃ decision, m.revocation.site.check initial = some decision

abbrev ContinuingRevocation.LaterApplies
    (m : ContinuingRevocation Occurrence Certificate Moment) (initial action : Occurrence) : Prop :=
  m.InitiallyChecked initial ∧ m.revocation.validation.validation.Applies action ∧
    m.continues initial action ∧ m.revocation.certificate initial = m.revocation.certificate action ∧
    m.before (m.moment initial) (m.moment action) ∧ m.privileged action

/-- Actual consequence, independently of whether the later check was missing,
wrong, or ignored. The revocation is later than the initial good status, is
already effective by the action, and remains effective at that action. -/
structure PostInitialRevocationExecution
    (m : ContinuingRevocation Occurrence Certificate Moment) (initial revoked action : Occurrence) : Prop where
  applies : m.LaterApplies initial action
  initialAccepted : m.revocation.site.check initial = some true
  initiallyGood : m.revocation.status initial (m.revocation.certificate initial) = .good
  sameRevokedCertificate : m.revocation.certificate revoked = m.revocation.certificate action
  laterRevoked : m.before (m.moment initial) (m.moment revoked)
  effectiveByAction : m.before (m.moment revoked) (m.moment action) ∨ m.moment revoked = m.moment action
  revokedStatus : m.revocation.status revoked (m.revocation.certificate revoked) = .revoked
  stillRevoked : m.revocation.status action (m.revocation.certificate action) = .revoked
  executed : m.executed action

theorem currentRevocationCheck_with_enforcement_excludes_postRevocationExecution
    {m : ContinuingRevocation Occurrence Certificate Moment} {initial revoked action}
    (correct : m.revocation.validation.validation.Correct action)
    (enforced : m.executed action → m.revocation.site.check action = some true) :
    ¬ PostInitialRevocationExecution m initial revoked action := by
  intro attack
  have acceptable := Decision.accepted_implies_property correct (enforced attack.executed)
  change (m.revocation.status action (m.revocation.certificate action)).Acceptable (m.revocation.unknownAllowed action) at acceptable
  rw [attack.stillRevoked] at acceptable
  exact acceptable

end CWE
