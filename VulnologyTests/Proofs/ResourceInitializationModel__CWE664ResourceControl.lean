import Vulnology.CWE.ResourceInitializationModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.ResourceInitializationModel__CWE664ResourceControl

theorem case_665_to_664_lifecycle_control : (
open CWE in ∀ {S R Event : Type} (m : ResourceInitialization R S) (p : ResourceProtocol S Event R)
    (initial state : S) (resource : R),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → ImproperInitialization m resource state →
    (m.history.inScope resource state → p.inScope state resource) →
    (m.due resource state → p.controlled state resource → ¬ m.violatesContract resource state) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state resource reached wrong => by
  intro scope contract
  exact p.loss_at reached (scope wrong.1) (fun controlled => contract wrong.2.1 controlled wrong.2.2)

end VulnologyTests.Proofs.ResourceInitializationModel__CWE664ResourceControl
