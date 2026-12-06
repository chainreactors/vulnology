import Vulnology.CWE.PriorCheckDiscipline

namespace VulnologyTests.Proofs.PriorCheckDiscipline

theorem case_414_unexpected_unchecked_use : (
open CWE in ∀ {R T K S E L A : Type} (o : LockOperation R T) (checks : List (LockPresenceObservation K T))
    (order : EventOrder.Strict T) (sensitive : R → T → Prop) (relevant : R → T → List K)
    (p : LockingDiscipline S E L A) (initial here : S) (trace : List E) (lock : L) (actor : A)
    (t : T) (_time : o.moment = some t) (_ran : TransitionSystem.Runs p.step initial trace here)
    (_scope : p.inScope lock) (_involved : p.involved here lock actor)
    (_contract : p.controlled here lock actor → sensitive o.resource t → relevant o.resource t ≠ [] →
      ∃ c ∈ checks, c.lock ∈ relevant o.resource t ∧ order.before c.moment t)
    (_unexpected : p.unexpected here lock actor)
    (_bad : MissingLockCheck o checks order sensitive relevant), ImproperLocking p initial
) :=
@CWE.PriorCheck.improper_discipline

theorem case_414_properly_held_unchecked : (
open CWE in ∃ p : LockingDiscipline Unit Unit Unit Unit,
      MissingLockCheck (⟨(),some ()⟩ : LockOperation Unit Unit) ([] : List (LockPresenceObservation Unit Unit))
        ⟨fun _ _ => False,fun _ h => h,fun h _ => h⟩ (fun _ _ => True) (fun _ _ => [()]) ∧
      ¬ ImproperLocking p ()
) :=
@CWE.PriorCheck.properly_held_unchecked

end VulnologyTests.Proofs.PriorCheckDiscipline
