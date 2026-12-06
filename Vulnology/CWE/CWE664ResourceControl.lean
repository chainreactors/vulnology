import Vulnology.Theories.EventOrder
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.ResourceLifetime

/-! CWE-664, Pillar. An actual finite execution loses required control of a
resource. The approved invariant covers the relevant lifecycle phases. -/
namespace CWE

abbrev ImproperResourceControl (p : ResourceProtocol Machine Event Resource) (initial : Machine) : Prop :=
  TransitionSystem.Vulnerable p.step p.Safe initial

theorem resourceInvariant_excludes_improperResourceControl
    (p : ResourceProtocol Machine Event Resource) {initial : Machine}
    (start : p.Safe initial)
    (preserves : ∀ state event next, p.step state event next → p.Safe state → p.Safe next) :
    ¬ ImproperResourceControl p initial :=
  TransitionSystem.invariant_excludes_violation start preserves

theorem ResourceProtocol.loss_at {Machine Event Resource : Type}
    (p : ResourceProtocol Machine Event Resource) {initial state resource}
    (reached : ∃ trace, TransitionSystem.Runs p.step initial trace state)
    (scope : p.inScope state resource) (lost : ¬ p.controlled state resource) :
    ImproperResourceControl p initial := by
  obtain ⟨trace,run⟩ := reached
  exact ⟨trace,state,run,fun safe => lost (safe resource scope)⟩

end CWE
