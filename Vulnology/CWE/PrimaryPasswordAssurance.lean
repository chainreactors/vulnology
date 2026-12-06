import Vulnology.CWE.PrimaryPasswordAuthentication
import Vulnology.CWE.AuthenticationModel

namespace CWE.AuthenticationMethodUse

/-- Restrict a method trace to the same reached identity claim as the final
authentication check. Additional gates can change that final decision. -/
def atIdentityCheck (a : Authentication Site Identity Evidence)
    (password : Method → Prop) (calls : Site → List (Role × Method)) :=
  ofCalls password a.Applies calls

theorem password_primary_weak_iff {a : Authentication Site Identity Evidence}
    {password : Method → Prop} {calls : Site → List (Role × Method)} {site}
    (used : PasswordPrimaryAuthentication (atIdentityCheck a password calls) site) :
    WeakAuthentication a site ↔ a.check site = some true ∧ ¬ a.Proven site := by
  rw [weakAuthentication_iff_unsupported_acceptance]
  exact and_iff_right used.1

end CWE.AuthenticationMethodUse
