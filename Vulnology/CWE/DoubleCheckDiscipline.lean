import Vulnology.CWE.DoubleCheckedLocking

namespace CWE.InitializationPlan

/-- For the parent, the same permitted execution must also violate the lock
discipline and cause unexpected behavior for an actor involved with that lock. -/
theorem to_lock_discipline (plan : InitializationPlan R L) (p : SynchronizationProtocol S E R A)
    (q : LockingDiscipline S E L A) (initial : S) (r : R)
    (sameStep : ∀ s e t, p.step s e t → q.step s e t)
    (aligned : ∀ lock final actor, plan = .doubleCheck r lock → p.used final r actor → ¬ p.coordinated final r →
      q.inScope lock ∧ q.involved final lock actor ∧ ¬ q.controlled final lock actor ∧ q.unexpected final lock actor)
    (bad : DoubleCheckedLocking plan p initial r) : ImproperLocking q initial := by
  obtain ⟨⟨lock, shape⟩, _, _, _, events, final, run, ⟨actor, used⟩, insufficient⟩ := bad
  exact ⟨events, final, TransitionSystem.simulation id sameStep run, lock, actor,
    aligned lock final actor shape used insufficient⟩

end CWE.InitializationPlan
