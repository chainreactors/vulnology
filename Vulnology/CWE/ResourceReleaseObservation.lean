import Vulnology.CWE.CWE826PrematureRelease

namespace CWE

/-- One observed release boundary for one lifetime. The history only projects
this boundary. Actors with outstanding plans need not perform a later action. -/
structure ReleaseObservation (Resource Actor : Type) where
  resource : Resource
  occurrence : Nat
  released : Bool
  users : List Actor

namespace ReleaseObservation

variable {Resource Actor : Type}

def history (o : ReleaseObservation Resource Actor) : ResourceHistory Resource Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  inScope r t := r = o.resource ∧ t = o.occurrence
  acquired _ _ := False
  lifetimeEnded r t := r = o.resource ∧ t = o.occurrence ∧ o.released = true
  released r t := r = o.resource ∧ t = o.occurrence ∧ o.released = true
  expired _ _ := False
  revoked _ _ := False
  operates r t := r = o.resource ∧ t = o.occurrence

def intendsUse (o : ReleaseObservation Resource Actor) (r : Resource) (t : Nat) (actor : Actor) : Prop :=
  r = o.resource ∧ t = o.occurrence ∧ actor ∈ o.users

abbrev premature (o : ReleaseObservation Resource Actor) :=
  PrematureResourceRelease o.history o.intendsUse o.resource o.occurrence

def violated (o : ReleaseObservation Resource Actor) := o.released && !o.users.isEmpty

theorem violated_iff (o : ReleaseObservation Resource Actor) : o.violated = true ↔ o.premature := by
  cases o with | mk resource occurrence released users =>
    cases users <;> simp [violated, premature, PrematureResourceRelease, history, intendsUse]

abbrev wrongPhase (o : ReleaseObservation Resource Actor) :=
  OperationInWrongPhase (o.history.releasePhase o.intendsUse) o.resource o.occurrence

theorem wrongPhase_iff (o : ReleaseObservation Resource Actor) : o.violated = true ↔ o.wrongPhase :=
  o.violated_iff.trans (prematureRelease_iff_wrongReleasePhase ..)

end ReleaseObservation
end CWE
