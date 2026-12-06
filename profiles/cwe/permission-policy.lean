/-! Small executable permission protocol shared by assignment, inheritance and
preservation examples. Actor identifiers are unbounded. A world ACL entry is
distinct from an owner entry, and owner remapping preserves world entries. -/
namespace CWE.PermissionProtocol

inductive Access where
  | read
  | write
  deriving DecidableEq

structure Policy where
  owner : Nat
  worldRead : Bool
  worldWrite : Bool
  deriving DecidableEq

def Policy.world (policy : Policy) : Access → Bool
  | .read => policy.worldRead
  | .write => policy.worldWrite

abbrev Policy.Allows (policy : Policy) (actor : Nat) (action : Access) : Prop :=
  actor = policy.owner ∨ policy.world action = true

def securePolicy (owner : Nat) : Policy := ⟨owner, false, false⟩

theorem securePolicy_allows_iff (owner actor action) :
    (securePolicy owner).Allows actor action ↔ actor = owner := by
  cases action <;> simp [Policy.Allows, Policy.world, securePolicy]

def swapActor (left right actor : Nat) : Nat :=
  if actor = left then right else if actor = right then left else actor

theorem swapActor_left (left right) : swapActor left right left = right := by
  simp [swapActor]

theorem swapActor_involutive (left right actor) :
    swapActor left right (swapActor left right actor) = actor := by
  by_cases first : actor = left
  · subst actor
    by_cases same : right = left <;> simp [swapActor, same]
  · by_cases second : actor = right
    · subst actor
      simp [swapActor, first]
    · simp [swapActor, first, second]

def Policy.remap (policy : Policy) (owner : Nat) : Policy := { policy with owner := owner }

theorem remap_allows_iff (policy : Policy) (owner actor action) :
    (policy.remap owner).Allows actor action ↔
      ∃ origin, policy.Allows origin action ∧ actor = swapActor policy.owner owner origin := by
  constructor
  · rintro (owned | world)
    · exact ⟨policy.owner, Or.inl rfl, owned.trans (swapActor_left _ _).symm⟩
    · refine ⟨swapActor policy.owner owner actor, Or.inr world, ?_⟩
      exact (swapActor_involutive _ _ _).symm
  · rintro ⟨origin, owned | world, mapped⟩
    · subst origin
      exact Or.inl (mapped.trans (swapActor_left _ _))
    · exact Or.inr world

structure State where
  policy : Policy
  origin : Option Nat
  deriving DecidableEq

end CWE.PermissionProtocol
