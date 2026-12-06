import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.SynchronizationCWE667

/-! CWE-820 (Base, Incomplete): an actual concurrent-use access requiring
coordination occurs without an attempt to synchronize it. No harmful-result
premise; one unsynchronized path is not repaired by another participant. -/
namespace CWE

abbrev MissingSynchronization (p : SynchronizationProtocol Machine Event Resource Actor)
    (initial : Machine) : Prop :=
  ∃ events final, TransitionSystem.Runs p.step initial events final ∧ ∃ resource actor,
    p.inScope resource ∧ p.shared resource ∧ p.requiresCoordination resource ∧
      p.used final resource actor ∧ ¬ p.attempted final resource actor

theorem coordinatedAccessAttempted_excludes_missingSynchronization
    {p : SynchronizationProtocol Machine Event Resource Actor} {initial}
    (attempted : ∀ events final, TransitionSystem.Runs p.step initial events final →
      ∀ resource actor, p.used final resource actor → p.attempted final resource actor) :
    ¬ MissingSynchronization p initial := by
  rintro ⟨events, final, run, resource, actor, _, _, _, used, absent⟩
  exact absent (attempted events final run resource actor used)

end CWE
