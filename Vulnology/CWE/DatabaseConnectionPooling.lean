namespace CWE.DatabaseConnection

/-- The route records how an actual access obtained its database connection.
Handle identity is independent of the provider's pooling capability. -/
inductive Route (Handle : Type) where
  | other
  | pooled (handle : Handle)
  | unpooled (handle : Handle)
  deriving DecidableEq

structure Access (Resource Handle : Type) where
  resource : Resource
  route : Route Handle
  deriving DecidableEq

def Route.withoutPool : Route Handle → Bool
  | .unpooled _ => true
  | .other | .pooled _ => false

end CWE.DatabaseConnection

namespace CWE

def DatabaseAccessWithoutConnectionPooling (observed : List (DatabaseConnection.Access Resource Handle))
    (resource : Resource) : Prop :=
  ∃ a ∈ observed, a.resource = resource ∧ a.route.withoutPool = true

instance [DecidableEq Resource] (observed : List (DatabaseConnection.Access Resource Handle)) (resource : Resource) :
    Decidable (DatabaseAccessWithoutConnectionPooling observed resource) := by
  unfold DatabaseAccessWithoutConnectionPooling
  infer_instance

namespace DatabaseConnection

theorem append_iff (xs ys : List (Access R H)) (r : R) :
    DatabaseAccessWithoutConnectionPooling (xs ++ ys) r ↔
      DatabaseAccessWithoutConnectionPooling xs r ∨ DatabaseAccessWithoutConnectionPooling ys r := by
  constructor
  · rintro ⟨a, mem, witness⟩
    rcases List.mem_append.mp mem with left | right
    · exact Or.inl ⟨a, left, witness⟩
    · exact Or.inr ⟨a, right, witness⟩
  · rintro (⟨a, mem, h⟩ | ⟨a, mem, h⟩)
    · exact ⟨a, List.mem_append.mpr (Or.inl mem), h⟩
    · exact ⟨a, List.mem_append.mpr (Or.inr mem), h⟩

end DatabaseConnection
end CWE
