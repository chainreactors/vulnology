import Vulnology.Theories.TransitionSystem

/-! CWE-832 is an attempted unlock in a positively known unlocked pre-state.
The transition is real and feasible. Success, damage, a repeated call, an
independent call budget and a critical-resource label are not requirements. -/
namespace CWE

structure UnlockProtocol (State Event Resource Actor : Type) where
  step : State → Event → State → Prop
  attemptedUnlock : State → Event → State → Resource → Actor → Prop
  knownUnlocked : State → Resource → Prop

def UnlockOfUnlockedResource {State Event Resource Actor : Type} (p : UnlockProtocol State Event Resource Actor) (initial : State) : Prop :=
  ∃ events before event after resource actor,
    TransitionSystem.Runs p.step initial events before ∧ p.step before event after ∧
      p.attemptedUnlock before event after resource actor ∧ p.knownUnlocked before resource

theorem no_actual_attempt_excludes_832 {State Event Resource Actor : Type}
    (p : UnlockProtocol State Event Resource Actor) (initial : State)
    (absent : ∀ before event after resource actor,
      ¬ p.attemptedUnlock before event after resource actor) :
    ¬ UnlockOfUnlockedResource p initial := by
  rintro ⟨_, before, event, after, resource, actor, _, _, attempted, _⟩
  exact absent before event after resource actor attempted

theorem no_known_unlocked_excludes_832 {State Event Resource Actor : Type}
    (p : UnlockProtocol State Event Resource Actor) (initial : State)
    (absent : ∀ state resource, ¬ p.knownUnlocked state resource) :
    ¬ UnlockOfUnlockedResource p initial := by
  rintro ⟨_, before, _, _, resource, _, _, _, _, unlocked⟩
  exact absent before resource unlocked

end CWE
