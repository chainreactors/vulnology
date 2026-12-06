import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.SynchronizationCWE662

/-! CWE-667 (Class, Draft): real acquisition/release involvement violates
the independent complete lock contract and causes unexpected state/behavior.
No requirement for a collision, and no union of lower-level weaknesses. -/
namespace CWE

abbrev ImproperLocking (p : LockingDiscipline Machine Event Lock Actor) (initial : Machine) : Prop :=
  ∃ events final, TransitionSystem.Runs p.step initial events final ∧ ∃ lock actor,
    p.inScope lock ∧ p.involved final lock actor ∧ ¬ p.controlled final lock actor ∧
      p.unexpected final lock actor

theorem lockContractEnforced_excludes_improperLocking
    {p : LockingDiscipline Machine Event Lock Actor} {initial}
    (enforced : ∀ events final, TransitionSystem.Runs p.step initial events final →
      ∀ lock actor, p.inScope lock → p.involved final lock actor → p.controlled final lock actor) :
    ¬ ImproperLocking p initial := by
  rintro ⟨events, final, run, lock, actor, scope, involved, incorrect, _⟩
  exact incorrect (enforced events final run lock actor scope involved)

end CWE
