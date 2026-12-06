import Vulnology.CWE.DataPropagationModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.DataPropagationModel__CWE664ResourceControl

theorem case_1475_to_664_lifecycle_control : (
open CWE in ∀ {S Receiver R Event : Type} (m : DataStatePropagation S Receiver R) (p : ResourceProtocol S Event R)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → IncompleteDataStatePropagation m state →
    (∀ r, m.securityCritical state r → m.needed state (m.receiver state) r → p.inScope state r) →
    (∀ r, m.passesControl state (m.receiver state) ∨ m.transitionsState state (m.receiver state) →
      m.needed state (m.receiver state) r → p.controlled state r → m.provided state (m.receiver state) r) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope contract
  obtain ⟨_,handoff,r,critical,needed,missing⟩ := wrong
  exact p.loss_at reached (scope r critical needed) (fun controlled => missing (contract r handoff needed controlled))

end VulnologyTests.Proofs.DataPropagationModel__CWE664ResourceControl
