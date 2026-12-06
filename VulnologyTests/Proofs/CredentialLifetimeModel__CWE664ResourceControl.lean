import Vulnology.CWE.CredentialLifetimeModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.CredentialLifetimeModel__CWE664ResourceControl

theorem case_1472_to_664_lifecycle_control : (
open CWE in ∀ {S R T Event : Type} (m : CredentialLifetime S R T) (p : ResourceProtocol S Event R)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → GenerationOfCredentialWithLongExpiration m state →
    (∀ r, m.generates state r ∨ m.relies state r → p.inScope state r) →
    (∀ r, p.controlled state r → ∃ period, m.period state r = some period ∧ ¬ m.tooLong state r period) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope contract
  obtain ⟨_,r,active,expired⟩ := wrong
  apply p.loss_at reached (scope r active)
  intro controlled
  obtain ⟨period,known,allowed⟩ := contract r controlled
  rcases expired with absent | ⟨other,same,tooLong⟩
  · rw [absent] at known; contradiction
  · exact allowed (Option.some.inj (same.symm.trans known) ▸ tooLong)

end VulnologyTests.Proofs.CredentialLifetimeModel__CWE664ResourceControl
