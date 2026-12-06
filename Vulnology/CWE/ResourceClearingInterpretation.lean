import Vulnology.CWE.ResourceClearingRuntime

/-! Models are sealed to the actual full or partial execution, never an
arbitrary supplied state. Content at a boundary comes from that same release
record and current storage snapshot. No read is required for either weakness. -/
namespace CWE.ResourceClearingRuntime

def Step (program : Program) (policy : Policy) (before : State)
    (command : Command) (after : State) : Prop :=
  before.errors = [] ∧ after = (dispatch program policy before command).1

def execution (program : Program) (policy : Policy) (commands : List Command) : Evaluation :=
  evaluate program ⟨921,some policy,some commands⟩

def releasedAt (state : State) (occurrence : Nat) (resource : Snapshot) : Prop :=
  ∃ boundary, Event.released boundary ∈ state.trace ∧
    boundary.occurrence = occurrence ∧ boundary.resource = resource

def calledAt (state : State) (occurrence : Nat) (resource : Snapshot) : Prop :=
  ∃ call, Event.realloc call ∈ state.trace ∧
    call.occurrence = occurrence ∧ call.original = resource

def clearingModel (program : Program) (policy : Policy) (commands : List Command) :
    ResourceClearing Nat (Nat × Nat) Snapshot Int where
  content := {
    inScope := fun occurrence => ∃ resource, releasedAt (execution program policy commands).state occurrence resource
    produced := releasedAt (execution program policy commands).state
    contains := fun resource information => information ∈ resource.words
    sensitive := fun information => sensitivity policy information = .ok true }
  resource := fun resource => (resource.address,resource.extent)
  releasedForReuse := releasedAt (execution program policy commands).state
  criticalTransition := fun _ _ => False
  mustRemove := fun occurrence resource information => ∃ boundary,
    Event.released boundary ∈ (execution program policy commands).state.trace ∧
    boundary.occurrence = occurrence ∧ boundary.resource = resource ∧
    authorization policy boundary.nextControl information = .ok false

def reallocationModel (program : Program) (policy : Policy) (commands : List Command) :
    HeapReallocation Nat (Nat × Nat) Snapshot Int where
  content := {
    inScope := fun occurrence => ∃ resource, calledAt (execution program policy commands).state occurrence resource
    produced := calledAt (execution program policy commands).state
    contains := fun resource information => information ∈ resource.words
    sensitive := fun information => sensitivity policy information = .ok true }
  resource := fun resource => (resource.address,resource.extent)
  heap := fun resource => resource.heap = true
  invokesRealloc := calledAt (execution program policy commands).state

end CWE.ResourceClearingRuntime
