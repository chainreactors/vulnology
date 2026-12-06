namespace CWE

/-- Each position is one interaction on the history identified by the context.
The approved selector binds the actor, kind of interaction and counting window.
A context can represent a timed interval or a complete session. -/
structure InteractionFrequency (Actor Context Event : Type) where
  feasible : Actor → Context → Prop
  maximum : Actor → Context → Option Nat
  events : Context → List Event
  counts : Actor → Context → Event → Bool

def InteractionFrequency.count (m : InteractionFrequency A C E) (a : A) (c : C) :=
  (m.events c).countP (m.counts a c)

/-- CWE-799, Class. An applicable limit is exceeded on a feasible interaction history. -/
def ImproperControlOfInteractionFrequency (m : InteractionFrequency A C E) (a : A) (c : C) : Prop :=
  m.feasible a c ∧ ∃ limit, m.maximum a c = some limit ∧ limit < m.count a c

theorem bounded_interactions_exclude_frequency_error {m : InteractionFrequency A C E} {a c}
    (bounded : ∀ limit, m.maximum a c = some limit → m.count a c ≤ limit) :
    ¬ ImproperControlOfInteractionFrequency m a c := by
  rintro ⟨_, limit, required, excess⟩
  exact Nat.not_lt_of_ge (bounded limit required) excess

end CWE
