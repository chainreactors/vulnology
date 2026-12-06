import Vulnology.CWE.ExclusiveLockDiscipline

namespace VulnologyTests.Proofs.ExclusiveLockDiscipline

theorem case_413_unexpected_unprotected_use : (
open CWE in ∀ {R T K S E L A : Type} (o : LockOperation R T) (arrangements : List K)
    (exclusive : R → T → Prop) (correct : R → T → K → Prop) (p : LockingDiscipline S E L A)
    (initial here : S) (trace : List E) (lock : L) (actor : A) (t : T) (_time : o.moment = some t)
    (_ran : TransitionSystem.Runs p.step initial trace here) (_scope : p.inScope lock)
    (_involved : p.involved here lock actor)
    (_coverage : p.controlled here lock actor → exclusive o.resource t →
      ∃ k ∈ arrangements, correct o.resource t k)
    (_unexpected : p.unexpected here lock actor)
    (_bad : ImproperResourceLocking o arrangements exclusive correct), ImproperLocking p initial
) :=
@CWE.ExclusiveLock.improper_discipline

theorem case_413_ordinary_effect : (
open CWE in ∃ p : LockingDiscipline Unit Unit Unit Unit,
      ImproperResourceLocking (⟨(),some ()⟩ : LockOperation Unit Unit) ([] : List Unit)
        (fun _ _ => True) (fun _ _ _ => True) ∧ ¬ ImproperLocking p ()
) :=
@CWE.ExclusiveLock.ordinary_effect

end VulnologyTests.Proofs.ExclusiveLockDiscipline
