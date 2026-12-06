import Vulnology.CWE.CredentialExpirationCheck
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.CredentialExpirationCheck__AuthorizationRules

theorem case_1469_to_284_received_expired_credential_opens_the_same_request : (
open CWE in ∀ {O C : Type} (m : CredentialExpirationChecking O C) (expired : O → C → Prop)
    (access : AccessControl (O × C)) o c,
  m.credential o = some c → expired o c →
  (m.inScope o → m.received o → access.inScope (o,c)) →
  (access.intended (o,c) → ¬ expired o c) →
  (m.received o → m.credential o = some c → ¬ m.checks o c → access.effective (o,c)) →
  ImproperCheckForCredentialExpiration m o → ImproperAccessControl access (o,c)
) :=
by
  intro O C m expired access o c received expiredNow scope allowed admission
  rintro ⟨inScope, reached, other, observed, unchecked⟩
  have same : other = c := Option.some.inj (observed.symm.trans received)
  subst other
  exact CWE.unauthorizedAccess_implies_improperAccessControl
    ⟨scope inScope reached, fun intended => allowed intended expiredNow, admission reached received unchecked⟩

end VulnologyTests.Proofs.CredentialExpirationCheck__AuthorizationRules
