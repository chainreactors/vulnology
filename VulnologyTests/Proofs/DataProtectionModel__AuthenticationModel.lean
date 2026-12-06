import Vulnology.CWE.DataProtectionModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.DataProtectionModel__AuthenticationModel

theorem case_522_to_1390_accepted_claim : (
open CWE in ∀ {S I Carrier R Channel Actor Id : Type}
    (m : CredentialProtection S I Carrier R Channel Actor) (a : Authentication S Id I) (s : S),
  InsufficientlyProtectedCredentials m s → a.Applies s → a.check s = some true →
  a.evidence s = m.disclosure.handling.information s →
  (∀ id carrier location actor, a.supports s (m.disclosure.handling.information s) id →
    m.disclosure.handling.Present s carrier location → m.disclosure.canObserve actor location carrier →
    m.disclosure.canRecover actor carrier (m.disclosure.handling.information s) →
    m.disclosure.authorized actor (m.disclosure.handling.information s)) → WeakAuthentication a s
) :=
open CWE in fun m a s ⟨_,carrier,location,actor,present,unauthorized,seen,recovered⟩ ⟨applies,id,claim⟩ accepted evidence custody => by
  apply a.weak_at_claim applies claim accepted
  intro support
  rw [evidence] at support
  exact unauthorized (custody id carrier location actor support present seen recovered)

end VulnologyTests.Proofs.DataProtectionModel__AuthenticationModel
