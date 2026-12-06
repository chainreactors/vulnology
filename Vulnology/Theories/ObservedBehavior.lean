import Vulnology.Theories.SpecifiedBehavior

namespace SpecifiedBehavior

/-- One recorded performance with an independently supplied policy for its subject and scenario. -/
def observed (subject : S) (scenario : T) (actual : O) (allowed : O → Prop) : Model Unit S T O where
  inScope _ := True
  specified _ s t := s = subject ∧ t = scenario
  performs _ s t o := s = subject ∧ t = scenario ∧ o = actual
  conforms _ _ _ := allowed

theorem observed_violation_iff (s : S) (t : T) (o : O) (allowed : O → Prop) :
    Violation (observed s t o allowed) () ↔ ¬ allowed o := by
  constructor
  · rintro ⟨_, _, _, _, _, ⟨_, _, rfl⟩, wrong⟩
    exact wrong
  · intro wrong
    exact ⟨trivial, s, t, o, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, wrong⟩

end SpecifiedBehavior
