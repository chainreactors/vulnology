import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.ResourceReleaseRules__CWE664ResourceControl

theorem case_404_to_664_lifecycle_control : (
open CWE in ∀ {S R Event : Type} (m : ResourceRelease R S) (p : ResourceProtocol S Event R)
    (initial state : S) (resource : R),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → ImproperResourceRelease m resource state →
    (m.history.inScope resource state → p.inScope state resource) →
    (p.controlled state resource → m.releaseDue resource state →
      ∃ t, m.history.AtOrBefore t state ∧ m.history.released resource t ∧ m.correctRelease resource t) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state resource reached wrong => by
  intro scope release
  exact p.loss_at reached (scope wrong.1) (fun controlled => wrong.2.2 (release controlled wrong.2.1))

end VulnologyTests.Proofs.ResourceReleaseRules__CWE664ResourceControl
