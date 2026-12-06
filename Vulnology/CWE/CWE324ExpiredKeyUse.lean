import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CredentialExpirationInput
import Vulnology.CWE.CWE672OperationAfterRelease

namespace CWE

open CredentialExpirationInput (ExpirationContext)

/-- An actual use of this cryptographic key incarnation at this occurrence,
under the expiration context independently established for that pair. -/
def UseOfKeyPastExpiration (use : CredentialUse Site Deployment Key)
    (context : Site → Key → Option ExpirationContext) (site : Site) (key : Key) : Prop :=
  use.Used site key ∧ use.kind key = .cryptographicKey ∧
    ∃ valid, context site key = some valid ∧ valid.Expired

/-- The CWE-672 specialization needs an ordering of events for this same
lifetime. A clock comparison alone supplies no event identifier. -/
theorem expiredKeyUse_implies_operationAfterRelease
    {use : CredentialUse Site Deployment Key} {context : Site → Key → Option ExpirationContext} {site key}
    (history : ResourceHistory Key Site)
    (operation : use.Used site key → history.inScope key site ∧ history.operates key site)
    (expiry : ∀ valid, context site key = some valid → valid.Expired →
      ∃ prior, history.before prior site ∧ history.expired key prior)
    (wrong : UseOfKeyPastExpiration use context site key) :
    OperationAfterRelease history key site := by
  obtain ⟨used, _, valid, atUse, expired⟩ := wrong
  obtain ⟨prior, before, invalid⟩ := expiry valid atUse expired
  exact ⟨(operation used).1, (operation used).2, prior, before, Or.inr (Or.inl invalid)⟩

end CWE
