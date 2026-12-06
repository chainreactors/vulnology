import Vulnology.CWE.ThreadSharedData
import Vulnology.CWE.PublishedCellSource

namespace CWE.ThreadDataPublication

/-- Keep the participant on each access while projecting memory effects into
the existing write-once protocol. Independent goroutines are logical threads. -/
structure State (V : Type) where
  memory : OncePublication.State V
  lastUser : Option Bool

def initial : State V := ⟨OncePublication.initial, none⟩

def Step (s : State V) (event : Bool × OncePublication.Event V) (t : State V) : Prop :=
  OncePublication.Step s.memory event.2 t.memory ∧
    t.lastUser = (match event.2 with | .wait => s.lastUser | _ => some event.1)

def protocol (V : Type) : SynchronizationProtocol (State V) (Bool × OncePublication.Event V) Unit Bool where
  step := Step
  inScope _ := True
  shared _ := True
  requiresExclusive _ := False
  requiresCoordination _ := True
  overlaps _ _ _ _ := False
  used s _ actor := s.lastUser = some actor
  attempted _ _ _ := True
  coordinated s _ := s.memory.coherent

def data : ThreadSharedData Unit Bool := ⟨fun _ => True, fun _ _ _ => True⟩

theorem safe (V : Type) : ¬ UnsynchronizedAccessToSharedData data (protocol V) initial := by
  apply ThreadSharedData.protected_accesses
  intro tr final run r a b access
  refine ⟨trivial, ?_⟩
  exact TransitionSystem.invariant (safe := fun s : State V => s.memory.coherent)
    (fun s e t step h => OncePublication.preserves _ e.2 _ step.1 h)
    (show (initial : State V).memory.coherent from ⟨rfl, Or.inl rfl⟩) run

/-- Establish that an actual access with a distinct eligible peer is reachable
for either participant. The safety proof does not depend on an empty scope. -/
theorem reachable (v : V) (actor : Bool) : ∃ tr final,
    TransitionSystem.Runs (protocol V).step initial tr final ∧
    data.Access (protocol V) final () actor (!actor) := by
  let published : State V := ⟨⟨some v, [v], none⟩, some actor⟩
  have step : Step initial (actor, .install v) published := ⟨.install _ _ rfl, rfl⟩
  refine ⟨_,published,.cons step (.nil _),trivial,trivial,trivial,trivial,?_,trivial,rfl⟩
  cases actor <;> decide

end CWE.ThreadDataPublication

namespace CWE.PublishedCell

def sharedDataRule : SourceInspection.Rule Report Review Error Layout where
  inspect := inspect
  meaning _ := UnsynchronizedAccessToSharedData ThreadDataPublication.data
    (ThreadDataPublication.protocol (Nat × String)) ThreadDataPublication.initial
  decideMeaning _ := .isFalse (ThreadDataPublication.safe _)

end CWE.PublishedCell
