import Vulnology.CWE.SynchronizationModel

namespace CWE.LockOperation

/-- Relate the same resource occurrence to its reached lock and actor.
A violated child contract establishes the discipline failure only when such a
failure also produced unexpected behavior for this lock and actor. -/
theorem disciplineFailure {S E L A : Type} (p : LockingDiscipline S E L A) (initial here : S)
    (trace : List E) (lock : L) (actor : A) (executed : TransitionSystem.Runs p.step initial trace here)
    (scope : p.inScope lock) (involved : p.involved here lock actor)
    (uncontrolled : ¬ p.controlled here lock actor) (unexpected : p.unexpected here lock actor) :
    ImproperLocking p initial := ⟨trace,here,executed,lock,actor,scope,involved,uncontrolled,unexpected⟩

theorem withoutConsequence {S E L A : Type} (p : LockingDiscipline S E L A) (initial : S)
    (ordinary : ∀ s l a, ¬ p.unexpected s l a) : ¬ ImproperLocking p initial := by
  rintro ⟨_,s,_,l,a,_,_,_,bad⟩
  exact ordinary s l a bad

end CWE.LockOperation
