import Vulnology.CWE.PriorLockCheck
import Vulnology.CWE.ResourceLockDiscipline

namespace CWE.PriorCheck

theorem improper_discipline {R T K S E L A : Type} (o : LockOperation R T) (checks : List (LockPresenceObservation K T))
    (order : EventOrder.Strict T) (sensitive : R → T → Prop) (relevant : R → T → List K)
    (p : LockingDiscipline S E L A) (initial here : S) (trace : List E) (lock : L) (actor : A)
    (t : T) (time : o.moment = some t) (ran : TransitionSystem.Runs p.step initial trace here)
    (scope : p.inScope lock) (involved : p.involved here lock actor)
    (contract : p.controlled here lock actor → sensitive o.resource t → relevant o.resource t ≠ [] →
      ∃ c ∈ checks, c.lock ∈ relevant o.resource t ∧ order.before c.moment t)
    (unexpected : p.unexpected here lock actor)
    (bad : MissingLockCheck o checks order sensitive relevant) : ImproperLocking p initial := by
  obtain ⟨needs, applies, unchecked⟩ : sensitive o.resource t ∧ relevant o.resource t ≠ [] ∧
      ¬ ∃ c ∈ checks, c.lock ∈ relevant o.resource t ∧ order.before c.moment t := by
    simpa [MissingLockCheck, LockOperation.atUse, time] using bad
  exact LockOperation.disciplineFailure p initial here trace lock actor ran scope involved
    (fun controlled => unchecked (contract controlled needs applies)) unexpected

theorem properly_held_unchecked :
    ∃ p : LockingDiscipline Unit Unit Unit Unit,
      MissingLockCheck (⟨(),some ()⟩ : LockOperation Unit Unit) ([] : List (LockPresenceObservation Unit Unit))
        ⟨fun _ _ => False,fun _ h => h,fun h _ => h⟩ (fun _ _ => True) (fun _ _ => [()]) ∧
      ¬ ImproperLocking p () := by
  let p : LockingDiscipline Unit Unit Unit Unit :=
    ⟨fun _ _ _ => True,fun _ => True,fun _ _ _ => True,fun _ _ _ => True,fun _ _ _ => False⟩
  exact ⟨p, by simp [MissingLockCheck, LockOperation.atUse],
    lockContractEnforced_excludes_improperLocking (p := p) (fun _ _ _ _ _ _ _ => trivial)⟩

end CWE.PriorCheck
