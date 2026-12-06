import Vulnology.CWE.ExclusiveResourceLock
import Vulnology.CWE.ResourceLockDiscipline

namespace CWE.ExclusiveLock

theorem improper_discipline {R T K S E L A : Type} (o : LockOperation R T) (arrangements : List K)
    (exclusive : R → T → Prop) (correct : R → T → K → Prop) (p : LockingDiscipline S E L A)
    (initial here : S) (trace : List E) (lock : L) (actor : A) (t : T) (time : o.moment = some t)
    (ran : TransitionSystem.Runs p.step initial trace here) (scope : p.inScope lock)
    (involved : p.involved here lock actor)
    (coverage : p.controlled here lock actor → exclusive o.resource t →
      ∃ k ∈ arrangements, correct o.resource t k)
    (unexpected : p.unexpected here lock actor)
    (bad : ImproperResourceLocking o arrangements exclusive correct) : ImproperLocking p initial := by
  obtain ⟨needs, uncovered⟩ : exclusive o.resource t ∧ ¬ ∃ k ∈ arrangements, correct o.resource t k := by
    simpa [ImproperResourceLocking, LockOperation.atUse, time] using bad
  exact LockOperation.disciplineFailure p initial here trace lock actor ran scope involved
    (fun controlled => uncovered (coverage controlled needs)) unexpected

theorem ordinary_effect :
    ∃ p : LockingDiscipline Unit Unit Unit Unit,
      ImproperResourceLocking (⟨(),some ()⟩ : LockOperation Unit Unit) ([] : List Unit)
        (fun _ _ => True) (fun _ _ _ => True) ∧ ¬ ImproperLocking p () := by
  let p : LockingDiscipline Unit Unit Unit Unit :=
    ⟨fun _ _ _ => True,fun _ => True,fun _ _ _ => True,fun _ _ _ => False,fun _ _ _ => False⟩
  exact ⟨p, by decide, LockOperation.withoutConsequence p () (fun _ _ _ h => h)⟩

end CWE.ExclusiveLock
