import Vulnology.CWE.ThreadSharedData

namespace CWE.ThreadHandlerField

/-- A framework dispatches two overlapping requests to different workers. Each
request can supply either Boolean label for the same field. Its consumer expects
the label appropriate to its own request. This example needs no native data race. -/
structure State where
  field : Option Bool
  read : Option (Bool × Bool)

inductive Event where | store (worker value : Bool) | consume (worker : Bool)

def initial : State := ⟨none,none⟩

def apply (s : State) : Event → State
  | .store _ value => {s with field := some value}
  | .consume worker => {s with read := s.field.map (worker, ·)}

def protocol (attempted : Bool) : SynchronizationProtocol State Event Unit Bool where
  step s e t := t = apply s e
  inScope _ := True
  shared _ := True
  requiresExclusive _ := False
  requiresCoordination _ := True
  overlaps _ _ _ _ := False
  used s _ worker := ∃ value, s.read = some (worker,value)
  attempted _ _ _ := attempted = true
  coordinated s _ := ∀ worker value, s.read = some (worker,value) → value = worker

def handlers : ThreadSharedData Unit Bool := ⟨fun _ => True, fun _ _ _ => True⟩

def delivery (label : Bool) := apply (apply initial (.store false label)) (.consume true)

theorem delivery_run (attempt label : Bool) : TransitionSystem.Runs (protocol attempt).step initial
    [.store false label, .consume true] (delivery label) :=
  .cons (t := apply initial (.store false label)) rfl (.cons (t := delivery label) rfl (.nil _))

theorem influenced_value (attempt label : Bool) :
    ∃ final, TransitionSystem.Runs (protocol attempt).step initial [.store false label, .consume true] final ∧
      final.read = some (true,label) := ⟨_,delivery_run ..,rfl⟩

theorem invalid_delivery (attempt : Bool) :
    UnsynchronizedAccessToSharedData handlers (protocol attempt) initial := by
  refine ⟨_,_,delivery_run attempt false,(),true,false,?_,Or.inr ?_⟩
  · exact ⟨trivial,trivial,trivial,trivial,by decide,trivial,false,rfl⟩
  · intro valid
    exact Bool.noConfusion (valid true false rfl)

/-- An absent synchronization attempt can coincide with the expected label. -/
theorem missing_with_valid_output :
    ThreadSharedData.Unprotected (protocol false) (delivery true) () true ∧
    (protocol false).coordinated (delivery true) () := by
  refine ⟨Or.inl (by exact Bool.noConfusion), ?_⟩
  intro worker value h
  change some (true,true) = some (worker,value) at h
  cases h
  rfl

theorem attempted_without_missing : ¬ MissingSynchronization (protocol true) initial :=
  coordinatedAccessAttempted_excludes_missingSynchronization (fun _ _ _ _ _ _ => rfl)

theorem no_exclusive_overlap (attempt : Bool) : ¬ ImproperSynchronization (protocol attempt) initial := by
  rintro ⟨_,_,_,violated⟩
  exact violated (fun _ _ _ required => False.elim required)

end CWE.ThreadHandlerField
