import Vulnology.CWE.CWE675SingleOperation

namespace CWE

/-- A context identifies the action, its lifetime, and one reachable observation.
Invocation identities track actual performances. Choice identities track
simultaneously effective selections at that observation. -/
structure ActorAction (Actor Context Occurrence Choice : Type) where
  feasible : Actor → Context → Prop
  operations : OperationContext Actor Context Occurrence
  requiresUnique : Actor → Context → Prop
  active : Actor → Context → Choice → Prop

def ActorAction.ConflictingChoices (m : ActorAction A C O V) (a : A) (c : C) : Prop :=
  m.requiresUnique a c ∧ ∃ x y, x ≠ y ∧ m.active a c x ∧ m.active a c y

/-- CWE-837, Base. Both ways to violate the actor's contract use the same
actor and context. Successive replacements can leave a single active choice. -/
def ImproperEnforcementOfSingleUniqueAction (m : ActorAction A C O V) (a : A) (c : C) : Prop :=
  m.feasible a c ∧ ((∃ i, MultipleOperationsInSingleOperationContext m.operations a c i) ∨
    m.ConflictingChoices a c)

theorem enforced_action_limits_exclude_single_action_error {m : ActorAction A C O V} {a c}
    (performed : m.operations.onceOnly a c → ∀ i j, m.operations.performs a c i → m.operations.performs a c j → i = j)
    (active : m.requiresUnique a c → ∀ x y, m.active a c x → m.active a c y → x = y) :
    ¬ ImproperEnforcementOfSingleUniqueAction m a c := by
  rintro ⟨_, ⟨i, once, hi, j, ne, hj⟩ | ⟨unique, x, y, ne, hx, hy⟩⟩
  · exact ne (performed once j i hj hi)
  · exact ne (active unique x y hx hy)

end CWE
