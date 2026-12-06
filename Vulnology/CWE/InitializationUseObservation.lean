import Vulnology.CWE.InitializationUseModel

namespace CWE.InitializationUse

/-- A projection of one witnessed use, not a complete allocation history.
Resource identities include the storage lifetime. No raw bits or pointer value
are needed to classify initialization at this use. -/
structure Observation (Resource : Type u) where
  resource : Resource
  occurrence : Nat
  state : Option InitializationState
  variableStorage : Bool
  unreliable : Bool

def Observation.model [DecidableEq Resource] (observation : Observation Resource) : InitializationUse Resource Nat Unit where
  initialization := {
    history := {
      before := Nat.lt
      irreflexive := Nat.lt_irrefl
      transitive := Nat.lt_trans
      inScope := fun resource moment => resource = observation.resource ∧ moment = observation.occurrence
      acquired := fun _ _ => False
      lifetimeEnded := fun _ _ => False
      released := fun _ _ => False
      expired := fun _ _ => False
      revoked := fun _ _ => False
      operates := fun resource moment => resource = observation.resource ∧ moment = observation.occurrence }
    due := fun _ _ => False
    critical := fun _ => False
    isVariable := fun resource => resource = observation.resource ∧ observation.variableStorage = true
    state := fun resource moment =>
      if resource = observation.resource ∧ moment = observation.occurrence then observation.state else none
    violatesContract := fun _ _ => False }
  uses := fun _ resource moment => resource = observation.resource ∧ moment = observation.occurrence
  unreliable := fun _ => observation.unreliable = true

theorem Observation.resource_iff [DecidableEq Resource] (observation : Observation Resource) :
    UseOfUninitializedResource observation.model () ↔ observation.state = some .uninitialized := by
  constructor
  · rintro ⟨resource, moment, ⟨rfl, rfl⟩, _, missing⟩
    simpa [model] using missing
  · intro missing
    exact ⟨observation.resource, observation.occurrence, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simpa [model] using missing⟩

end CWE.InitializationUse
