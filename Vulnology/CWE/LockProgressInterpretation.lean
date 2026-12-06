import Vulnology.CWE.LockProgressProtocol

/-! Interpretation uses actual ownership, pending program commands, first-call
accounting and real effects. No lock, release, progress or wait edge is inferred
from a reported label or the scheduler's decision not to run an enabled action. -/
namespace CWE.LockProgressInterpretation

open LockProgressRuntime

def history (state : Machine) : ResourceHistory Resource Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  inScope := fun resource tick => ∃ record ∈ state.trace,
    record.execution.tick = tick ∧ record.command.bind Command.resource = some resource
  acquired := fun resource tick => ∃ record ∈ state.trace,
    record.execution.tick = tick ∧ record.command = some (.acquire resource) ∧
      record.execution.acquired = some (SynchronizationRuntime.requiredLock resource)
  lifetimeEnded := fun _ _ => False
  released := fun resource tick => ∃ record ∈ state.trace,
    record.execution.tick = tick ∧ record.command = some (.release resource) ∧
      record.execution.released = some (SynchronizationRuntime.requiredLock resource)
  expired := fun _ _ => False
  revoked := fun _ _ => False
  operates := fun resource tick => ∃ record ∈ state.trace,
    record.execution.tick = tick ∧ record.command.bind Command.resource = some resource ∧ record.invoked = true

def owns (state : Machine) (actor : Actor) (resource : Resource) : Prop :=
  ((state.mutex resource).thread actor).held = some (SynchronizationRuntime.requiredLock resource)

def progress (implementation : Request → Actor → Machine → Status × Machine)
    (mode : Mode) (request : Request) : LockProgress Machine Actor Resource Actor where
  step := fun before actor after => after = (implementation request actor before).2
  eventActor := id
  progresses := fun before actor _ => (implementation request actor before).1 = .advanced
  operational := fun state => state.failure = none
  inScope := fun resource => request.task.mechanism resource = .mutex
  waiting := fun state actor resource => request.task.enabled actor = true ∧ (state.thread actor).waiting = some resource
  necessary := fun state actor resource => nextCommand mode actor state = some (.acquire resource)
  owns := owns

def acquireUnexpected (request : Request) (state : Machine) (resource : Resource) (actor : Actor) : Prop :=
  match request.task.mechanism resource with
  | .mutex => (state.thread actor).waiting = some resource ∧ owns state actor resource
  | .countingPool => request.allowance.acquire resource actor < (state.pool resource).held actor ∧
      (state.pool resource).available < request.task.capacity resource

/-- Bind a real successful unowned post to the actor and resource. A retained
anomaly label alone does not establish either the effect or its attribution. -/
def unownedPost (state : Machine) (resource : Resource) (actor : Actor) : Prop :=
  state.trace.any (fun record => decide (
    record.execution.actor = actor ∧ record.command = some (.release resource) ∧
    record.invoked = true ∧ record.execution.status = .advanced ∧
    record.execution.released = none ∧ record.poolBefore.isSome = true ∧
    record.poolAfter = record.poolBefore.map (fun available => available + 1))) = true

def releaseUnexpected (request : Request) (state : Machine) (resource : Resource) (actor : Actor) : Prop :=
  match request.task.mechanism resource with
  | .mutex => ∃ record ∈ state.trace, record.execution.actor = actor ∧
      record.command = some (.release resource) ∧ record.invoked = true ∧
      ∃ reason, record.execution.status = .error reason
  | .countingPool =>
      request.task.capacity resource <
        (state.pool resource).available + (state.pool resource).firstHeld + (state.pool resource).secondHeld ∧
      unownedPost state resource actor

def accounting (implementation : Request → Actor → Machine → Status × Machine)
    (request : Request) : LockCallAccounting Machine Actor Resource Actor where
  step := fun before actor after => after = (implementation request actor before).2
  inScope := fun _ => True
  critical := fun resource => request.task.critical resource = true
  acquireCalls := fun state resource actor => (state.thread actor).acquires.read resource
  releaseCalls := fun state resource actor => (state.thread actor).releases.read resource
  intendedAcquires := request.allowance.acquire
  intendedReleases := request.allowance.release
  unexpectedAcquire := acquireUnexpected request
  unexpectedRelease := releaseUnexpected request

/-- In the closed two-actor vocabulary a genuine multi-participant wait set
contains both actors. This derives membership; no absent actor is invented. -/
theorem two_actor_deadlocked {State Event Lock : Type}
    (p : LockProgress State Event Lock Actor) (state : State) (deadlocked : p.Deadlocked state) :
    ∀ actor, (∃ holder lock, actor ≠ holder ∧ p.inScope lock ∧
      p.waiting state actor lock ∧ p.necessary state actor lock ∧ p.owns state holder lock) ∧
      ¬ p.CanProgress state actor := by
  rcases deadlocked with ⟨_, participants, distinct, multiple, closed⟩
  cases participants with
  | nil => simp at multiple
  | cons chosen rest =>
    obtain ⟨⟨holder, lock, holderMember, different, _⟩, _⟩ := closed chosen (by simp)
    intro actor
    have member : actor ∈ chosen :: rest := by
      cases chosen <;> cases holder <;> cases actor <;> simp_all
    obtain ⟨⟨holder, lock, _, different, scope, waiting, needed, owned⟩, blocked⟩ := closed actor member
    exact ⟨⟨holder, lock, different, scope, waiting, needed, owned⟩, blocked⟩

end CWE.LockProgressInterpretation
