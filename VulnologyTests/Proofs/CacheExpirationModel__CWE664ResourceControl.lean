import Vulnology.CWE.CacheExpirationModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.CacheExpirationModel__CWE664ResourceControl

theorem case_1473_to_664_lifecycle_control : (
open CWE in ∀ {S R T Event : Type} (m : CacheExpiration S R T) (p : ResourceProtocol S Event R)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → ImproperExpirationOfCachedData m state →
    (∀ r, m.supports state r ∨ m.uses state r → p.inScope state r) →
    (∀ r, p.controlled state r → ∃ spec, m.expiration state r = some spec ∧ m.sufficient state r spec) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope contract
  obtain ⟨_,r,active,insufficient⟩ := wrong
  exact p.loss_at reached (scope r active) (fun controlled => insufficient (contract r controlled))

end VulnologyTests.Proofs.CacheExpirationModel__CWE664ResourceControl
