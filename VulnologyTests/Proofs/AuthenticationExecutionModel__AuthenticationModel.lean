import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationExecutionModel__AuthenticationModel

theorem case_290_to_1390_accepted_claim : (
open CWE in ∀ {S I E A : Type} (m : AuthenticationExecution S I E A) (s : S),
  AuthenticationSpoofing m s → (∀ identity, m.establishes s identity → m.authentication.check s = some true) →
  (∀ identity, m.authentication.supports s (m.authentication.evidence s) identity → m.legitimate s (m.actor s) identity) → WeakAuthentication m.authentication s
) :=
open CWE in fun _ _ => checkedSpoofing_implies_weakAuthentication

end VulnologyTests.Proofs.AuthenticationExecutionModel__AuthenticationModel
