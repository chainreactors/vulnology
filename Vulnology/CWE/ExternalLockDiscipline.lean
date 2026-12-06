import Vulnology.CWE.ExternalLockControl
import Vulnology.CWE.ResourceLockDiscipline

namespace CWE.LockControl

theorem to_discipline {m : LockControl L T A} (p : LockingDiscipline S E L A)
    {lock : L} {checks : List (LockPresenceObservation L T)} (initial : S)
    (alignment : ∀ c ∈ checks, c.lock = lock → m.state lock c.moment = some c.present →
      ∀ a, m.influences lock c.moment a → ¬ m.inSphere lock c.moment a →
      ∃ trace here, TransitionSystem.Runs p.step initial trace here ∧ p.inScope lock ∧ p.involved here lock a ∧
        (p.controlled here lock a → m.inSphere lock c.moment a) ∧ p.unexpected here lock a)
    (bad : UnrestrictedExternallyAccessibleLock m lock checks) : ImproperLocking p initial := by
  obtain ⟨c,member,same,checked,a,can,out⟩ := bad
  obtain ⟨trace,s,run,scope,involved,owned,unexpected⟩ := alignment c member same checked a can out
  exact LockOperation.disciplineFailure p _ s trace lock a run scope involved (fun h => out (owned h)) unexpected

def exampleControl (answer : Bool) : LockControl Unit Unit Bool where
  state _ _ := some answer
  influences _ _ a := a = true
  inSphere _ _ a := a = false

theorem observed_iff (actual reported : Bool) :
    UnrestrictedExternallyAccessibleLock (exampleControl actual) () [⟨(),(),reported⟩] ↔ actual = reported := by
  constructor
  · rintro ⟨c,mem,_,same,_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact Option.some.inj same
  · rintro rfl
    exact ⟨⟨(),(),actual⟩,by simp,rfl,rfl,true,rfl,fun h => Bool.false_ne_true (Eq.symm h)⟩

theorem unexercised_capability :
    ∃ p : LockingDiscipline Unit Unit Unit Bool,
      UnrestrictedExternallyAccessibleLock (exampleControl false) () [⟨(),(),false⟩] ∧ ¬ ImproperLocking p () := by
  let p : LockingDiscipline Unit Unit Unit Bool :=
    ⟨fun _ _ _ => False, fun _ => True, fun _ _ _ => False, fun _ _ _ => True, fun _ _ _ => False⟩
  exact ⟨p,(observed_iff _ _).2 rfl,LockOperation.withoutConsequence p () (fun _ _ _ h => h)⟩

end CWE.LockControl
