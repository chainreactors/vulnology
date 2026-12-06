import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.SynchronizationCWE820

/-! CWE-821 (Base, Incomplete): a real synchronization attempt protects an
actual concurrent resource use, but the same fixed program has a feasible
schedule violating its full coordination contract. A lucky trace is not a
universal correctness proof; logs cannot invent the counterexample schedule. -/
namespace CWE

abbrev IncorrectSynchronization (p : SynchronizationProtocol Machine Event Resource Actor)
    (initial : Machine) : Prop :=
  ∃ events final, TransitionSystem.Runs p.step initial events final ∧ ∃ resource actor,
    p.inScope resource ∧ p.shared resource ∧ p.requiresCoordination resource ∧
      p.used final resource actor ∧ p.attempted final resource actor ∧
        ¬ p.AllSchedulesCoordinated initial resource

theorem allSchedulesCoordinated_excludes_incorrectSynchronization
    {p : SynchronizationProtocol Machine Event Resource Actor} {initial}
    (correct : ∀ resource, p.inScope resource → p.shared resource → p.requiresCoordination resource →
      p.AllSchedulesCoordinated initial resource) : ¬ IncorrectSynchronization p initial := by
  rintro ⟨_, _, _, resource, _, scope, shared, required, _, _, incorrect⟩
  exact incorrect (correct resource scope shared required)

end CWE
