import Vulnology.CWE.ReflectionModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.ReflectionModel__AuthenticationModel

theorem case_301_to_1390_accepted_claim : (
open CWE in ∀ {S I A C K H R T M : Type} (r : AuthenticationReflection S I A C K H R T M) (original query reply s : S),
  AuthenticationReflectionAttack r original query reply s → (∀ identity, r.execution.establishes s identity → r.execution.authentication.check s = some true) →
  (∀ identity, r.execution.authentication.supports s (r.execution.authentication.evidence s) identity → r.execution.legitimate s (r.execution.actor s) identity) → WeakAuthentication r.execution.authentication s
) :=
open CWE in fun _ _ _ _ _ bad => checkedSpoofing_implies_weakAuthentication bad.spoofing

end VulnologyTests.Proofs.ReflectionModel__AuthenticationModel
