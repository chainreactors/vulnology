import Vulnology.CWE.UnlockUnlocked
import Vulnology.Mod.LockProgressSafety

/-! A binary mutex adapter over the existing operation interpreter. A missing
owner observation is not the known value `none`. Both complete owner values
must exclude the exact requested lock. Counting pools require another semantic
interpretation and are not classified here. -/
namespace CWE.UnlockUnlocked

open LockProgressRuntime

def knownUnlocked (state : Machine) (resource : Resource) : Prop :=
  ((state.mutex resource).thread .first).held ≠
    some (SynchronizationRuntime.requiredLock resource) ∧
  ((state.mutex resource).thread .second).held ≠
    some (SynchronizationRuntime.requiredLock resource)

instance (state : Machine) (resource : Resource) : Decidable (knownUnlocked state resource) := by
  unfold knownUnlocked
  infer_instance

theorem known_unlocked_excludes_owner (state resource actor)
    (unlocked : knownUnlocked state resource) :
    ((state.mutex resource).thread actor).held ≠
      some (SynchronizationRuntime.requiredLock resource) := by
  cases actor with
  | first => exact unlocked.1
  | second => exact unlocked.2

def attemptedUnlock (mode : Mode) (request : Request)
    (before : Machine) (event : Actor) (after : Machine) (resource : Resource) (actor : Actor) : Prop :=
  event = actor ∧ before.failure = none ∧ request.task.mechanism resource = .mutex ∧
    nextCommand mode actor before = some (.release resource) ∧
    ∃ record : Record, after.trace = before.trace ++ [record] ∧
      record.command = some (.release resource) ∧ record.invoked = true ∧
      record.execution.actor = actor ∧ record.execution.operation =
        some (.leaveUnlock resource (SynchronizationRuntime.requiredLock resource))

def interpretation (implementation : Mode → Request → Actor → Machine → Status × Machine)
    (mode : Mode) (request : Request) : UnlockProtocol Machine Actor Resource Actor where
  step := fun before actor after => after = (implementation mode request actor before).2
  attemptedUnlock := attemptedUnlock mode request
  knownUnlocked := knownUnlocked

inductive OwnershipFailure where
  | unknownObservation | unknownResource | unknownFirstOwner | unknownSecondOwner
  | resourceMismatch | ownershipMismatch | notBinaryMutex
  deriving DecidableEq

structure ObservedOwnership where
  resource : Option Resource
  first : Option (Option SynchronizationRuntime.Lock)
  second : Option (Option SynchronizationRuntime.Lock)
  deriving DecidableEq

def observedOwnership (state : Machine) (resource : Resource) : ObservedOwnership :=
  ⟨some resource, some ((state.mutex resource).thread .first).held,
    some ((state.mutex resource).thread .second).held⟩

/-- Observation checking is bound to this exact pre-state and resource. -/
def interpretOwnership (request : Request) (state : Machine) (resource : Resource)
    (observed : Option ObservedOwnership) : Except OwnershipFailure Bool :=
  match observed with
  | none => .error .unknownObservation
  | some evidence => match evidence.resource, evidence.first, evidence.second with
    | none, _, _ => .error .unknownResource
    | _, none, _ => .error .unknownFirstOwner
    | _, _, none => .error .unknownSecondOwner
    | some target, some first, some second =>
      if target ≠ resource then .error .resourceMismatch
      else if request.task.mechanism resource ≠ .mutex then .error .notBinaryMutex
      else if first ≠ ((state.mutex resource).thread .first).held ∨
          second ≠ ((state.mutex resource).thread .second).held then .error .ownershipMismatch
      else .ok (decide (first ≠ some (SynchronizationRuntime.requiredLock resource) ∧
        second ≠ some (SynchronizationRuntime.requiredLock resource)))

abbrev OwnershipHistory := List (Nat × Except OwnershipFailure Unit)

def observeOwnership (request : Request) (state : Machine) (resource : Resource)
    (observed : Option ObservedOwnership) (history : OwnershipHistory) :
    Except OwnershipFailure Bool × OwnershipHistory :=
  let result := interpretOwnership request state resource observed
  (result, history ++ [(request.occurrence, match result with
    | .ok _ => .ok () | .error reason => .error reason)])

theorem failed_observation_is_logged (request state resource observed history reason)
    (failed : interpretOwnership request state resource observed = .error reason) :
    observeOwnership request state resource observed history =
      (.error reason, history ++ [(request.occurrence, .error reason)]) := by
  simp only [observeOwnership, failed]

theorem observed_unlocked_requires_complete_actual_owners (request state resource)
    (mutex : request.task.mechanism resource = .mutex) :
    interpretOwnership request state resource (some (observedOwnership state resource)) =
      .ok (decide (knownUnlocked state resource)) := by
  simp [interpretOwnership, observedOwnership, mutex, knownUnlocked,
    Machine.thread]

theorem ordered_release_owns (state actor resource)
    (good : OrderedInvariant state)
    (release : nextCommand .ordered actor state = some (.release resource)) :
    ((state.mutex resource).thread actor).held =
      some (SynchronizationRuntime.requiredLock resource) := by
  have actorGood := good.2.1 actor
  rcases actorGood with ⟨bounded, primary, secondary, _⟩
  have stages : (state.thread actor).cursor = 0 ∨ (state.thread actor).cursor = 1 ∨
      (state.thread actor).cursor = 2 ∨ (state.thread actor).cursor = 3 ∨
      (state.thread actor).cursor = 4 ∨ (state.thread actor).cursor = 5 := by omega
  cases actor <;> cases resource <;>
    rcases stages with stage | stage | stage | stage | stage | stage
  all_goals simp_all [nextCommand, code, BankAt, Machine.thread, Machine.mutex,
    SynchronizationRuntime.Machine.thread, SynchronizationRuntime.requiredLock]

theorem ordered_all_schedules_safe (cells occurrence) :
    ¬ UnlockOfUnlockedResource (interpretation step .ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := by
  rintro ⟨events, before, event, after, resource, actor, run, _, attempted, unlocked⟩
  have good := ordered_all_runs run
  have held := ordered_release_owns before actor resource good attempted.2.2.2.1
  exact known_unlocked_excludes_owner before resource actor unlocked held

theorem halted_is_not_a_new_attempt (mode request state event after resource actor reason)
    (halted : state.failure = some reason) :
    ¬ attemptedUnlock mode request state event after resource actor := by
  rintro ⟨_, running, _⟩
  rw [halted] at running
  cases running

theorem pool_is_not_a_binary_mutex_attempt (mode request before event after resource actor)
    (pool : request.task.mechanism resource = .countingPool) :
    ¬ attemptedUnlock mode request before event after resource actor := by
  rintro ⟨_, _, mutex, _⟩
  rw [pool] at mutex
  cases mutex

end CWE.UnlockUnlocked
