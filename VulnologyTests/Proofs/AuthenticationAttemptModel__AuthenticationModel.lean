import Vulnology.CWE.AuthenticationAttemptModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationAttemptModel__AuthenticationModel

theorem case_307_to_1390_accepted_claim : (
open CWE in ∀ {K : Type} [DecidableEq K] (m : AuthenticationAttemptRestriction K) (w : AuthenticationAttemptWindow K)
    (a : Authentication (AuthenticationAttemptWindow K) K (List (AuthenticationAttemptEvent K))),
  ImproperAuthenticationAttemptRestriction m w → a.SiteApplies w → a.claimed w = some w.key →
  a.evidence w = m.events → a.check w = some true →
  (∀ history, a.supports w history w.key → w.failedCount history ≤ w.budget) → WeakAuthentication a w
) :=
open CWE in fun m w a ⟨_,_,_,_,_,over⟩ applies claim log accepted budget => a.weak_at_claim applies claim accepted
  (fun support => (Nat.not_lt_of_ge (budget m.events (log ▸ support))) over)

end VulnologyTests.Proofs.AuthenticationAttemptModel__AuthenticationModel
