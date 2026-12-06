import Vulnology.CWE.AuthenticationReplayModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationReplayModel__AuthenticationModel

theorem case_294_to_1390_accepted_claim : (
open CWE in ∀ {S I E A M T Time : Type} (r : AuthenticationReplay S I E A M T Time) (original replay : S),
  CaptureReplay r original replay →
  (∀ id, r.execution.establishes replay id → r.execution.authentication.check replay = some true) →
  (∀ id, r.execution.authentication.supports replay (r.material (r.message replay)) id →
    r.replayAuthorized original replay) → WeakAuthentication r.execution.authentication replay
) :=
open CWE in fun r original replay bad enforced reuse => by
  obtain ⟨applies,_,id,claimed,_,accepted⟩ := bad.establishment
  apply r.execution.authentication.weak_at_claim applies claimed (enforced id accepted)
  intro supported
  exact bad.unauthorizedReuse (reuse id (bad.replayMaterial.symm ▸ supported))

end VulnologyTests.Proofs.AuthenticationReplayModel__AuthenticationModel
