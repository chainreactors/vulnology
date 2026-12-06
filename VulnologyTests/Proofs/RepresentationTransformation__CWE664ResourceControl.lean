import Vulnology.Mod.RepresentationTransformation
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.RepresentationTransformation__CWE664ResourceControl

theorem case_1474_to_664_lifecycle_control : (
open CWE in ∀ {S A B M Event : Type} (m : RepresentationTransformation S A B M) (p : ResourceProtocol S Event A)
    (initial state : S) (resource : A),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → NonEquivalentTransformation m state →
    (m.transformation.Applied state → resource = m.transformation.input state) →
    (m.transformation.inScope state → p.inScope state (m.transformation.input state)) →
    (p.controlled state (m.transformation.input state) → m.Equivalent state) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state resource reached wrong => by
  intro identity scope contract
  obtain rfl := identity wrong.2.1
  exact p.loss_at reached (scope wrong.1) (fun controlled => wrong.2.2 (contract controlled))

end VulnologyTests.Proofs.RepresentationTransformation__CWE664ResourceControl
