import Vulnology.CWE.LockProgressInterpretation

/-! The ordered program has one global mutex order. This is an invariant of
arbitrary finite interleavings, including blocking polls and completed threads;
no fairness assumption or chosen serial execution establishes deadlock freedom. -/
namespace CWE.LockProgressRuntime


def BankAt (bank : SynchronizationRuntime.Machine) (actor : Actor) (resource : Resource) (held : Bool) : Prop :=
  (bank.thread actor).active = (if held then some resource else none) ∧
  (bank.thread actor).held = (if held then some (SynchronizationRuntime.requiredLock resource) else none)

def OrderedAt (state : Machine) (actor : Actor) : Prop :=
  (state.thread actor).cursor ≤ 5 ∧
    BankAt (state.mutex .primary) actor .primary
      (decide (1 ≤ (state.thread actor).cursor ∧ (state.thread actor).cursor ≤ 4)) ∧
    BankAt (state.mutex .secondary) actor .secondary
      (decide (2 ≤ (state.thread actor).cursor ∧ (state.thread actor).cursor ≤ 3)) ∧
    ((state.thread actor).waiting = none ∨
      ((state.thread actor).cursor = 0 ∧ (state.thread actor).waiting = some .primary) ∨
      ((state.thread actor).cursor = 1 ∧ (state.thread actor).waiting = some .secondary))

def OrderedInvariant (state : Machine) : Prop :=
  state.failure = none ∧ (∀ actor, OrderedAt state actor) ∧
    ∀ record ∈ state.trace, ∀ reason, record.execution.status ≠ .error reason

theorem ordered_initial (cells occurrence) : OrderedInvariant (initial (orderedRequest cells occurrence)) := by
  refine ⟨rfl, ?_, by simp [initial]⟩
  intro actor
  cases actor <;> simp [OrderedAt, BankAt, initial, orderedRequest, Machine.thread, Machine.mutex,
    SynchronizationRuntime.initial, SynchronizationRuntime.Machine.thread]

theorem forall_actor (property : Actor → Prop) :
    (∀ actor, property actor) ↔ property .first ∧ property .second :=
  ⟨fun all => ⟨all .first, all .second⟩, fun both actor => by cases actor <;> simp_all⟩

theorem ordered_first_step (cells occurrence state) (good : OrderedInvariant state) :
    OrderedInvariant (step .ordered (orderedRequest cells occurrence) .first state).2 := by
  rcases good with ⟨running, controls, traceGood⟩
  have firstGood := controls .first
  have secondGood := controls .second
  rcases firstGood with ⟨bounded, primary, secondary, waiting⟩
  have stages : state.first.cursor = 0 ∨ state.first.cursor = 1 ∨ state.first.cursor = 2 ∨
      state.first.cursor = 3 ∨ state.first.cursor = 4 ∨ state.first.cursor = 5 := by
    change state.first.cursor ≤ 5 at bounded
    omega
  rcases stages with stage | stage | stage | stage | stage | stage
  all_goals rcases waiting with waiting | ⟨stageWait, waiting⟩ | ⟨stageWait, waiting⟩
  all_goals try (simp [Machine.thread, stage] at stageWait)
  all_goals simp [Machine.thread, stage, BankAt, Machine.mutex,
    SynchronizationRuntime.Machine.thread] at primary secondary
  all_goals rcases primary with ⟨primaryActive, primaryHeld⟩
  all_goals rcases secondary with ⟨secondaryActive, secondaryHeld⟩
  all_goals simp only [Machine.thread] at waiting
  all_goals by_cases primaryBusy : state.primaryMutex.second.held = some .primary
  all_goals by_cases secondaryBusy : state.secondaryMutex.second.held = some .secondary
  all_goals simp [step, running, activeStep, orderedRequest, Task.enabled, Task.mechanism,
    nextCommand, code, mutexEffect, SynchronizationRuntime.move, Id.run,
    Machine.thread, Machine.setThread, Machine.mutex, Machine.setMutex,
    SynchronizationRuntime.Machine.thread, SynchronizationRuntime.Machine.setThread,
    SynchronizationRuntime.other, SynchronizationRuntime.requiredLock, Command.resource,
    OrderedInvariant, OrderedAt, BankAt, forall_actor, stage, waiting,
    primaryActive, primaryHeld, secondaryActive, secondaryHeld, primaryBusy, secondaryBusy,
    traceGood, secondGood]
  all_goals constructor
  all_goals first
    | simpa [OrderedAt, BankAt, Machine.thread, Machine.mutex,
        SynchronizationRuntime.Machine.thread, SynchronizationRuntime.requiredLock,
        primaryBusy, secondaryBusy] using secondGood
    | (intro record member reason
       rcases member with old | rfl
       · exact traceGood record old reason
       · simp)

theorem ordered_second_step (cells occurrence state) (good : OrderedInvariant state) :
    OrderedInvariant (step .ordered (orderedRequest cells occurrence) .second state).2 := by
  rcases good with ⟨running, controls, traceGood⟩
  have firstGood := controls .first
  have secondGood := controls .second
  rcases secondGood with ⟨bounded, primary, secondary, waiting⟩
  have stages : state.second.cursor = 0 ∨ state.second.cursor = 1 ∨ state.second.cursor = 2 ∨
      state.second.cursor = 3 ∨ state.second.cursor = 4 ∨ state.second.cursor = 5 := by
    change state.second.cursor ≤ 5 at bounded
    omega
  rcases stages with stage | stage | stage | stage | stage | stage
  all_goals rcases waiting with waiting | ⟨stageWait, waiting⟩ | ⟨stageWait, waiting⟩
  all_goals try (simp [Machine.thread, stage] at stageWait)
  all_goals simp [Machine.thread, stage, BankAt, Machine.mutex,
    SynchronizationRuntime.Machine.thread] at primary secondary
  all_goals rcases primary with ⟨primaryActive, primaryHeld⟩
  all_goals rcases secondary with ⟨secondaryActive, secondaryHeld⟩
  all_goals simp only [Machine.thread] at waiting
  all_goals by_cases primaryBusy : state.primaryMutex.first.held = some .primary
  all_goals by_cases secondaryBusy : state.secondaryMutex.first.held = some .secondary
  all_goals simp [step, running, activeStep, orderedRequest, Task.enabled, Task.mechanism,
    nextCommand, code, mutexEffect, SynchronizationRuntime.move, Id.run,
    Machine.thread, Machine.setThread, Machine.mutex, Machine.setMutex,
    SynchronizationRuntime.Machine.thread, SynchronizationRuntime.Machine.setThread,
    SynchronizationRuntime.other, SynchronizationRuntime.requiredLock, Command.resource,
    OrderedInvariant, OrderedAt, BankAt, forall_actor, stage, waiting,
    primaryActive, primaryHeld, secondaryActive, secondaryHeld, primaryBusy, secondaryBusy,
    traceGood, firstGood]
  all_goals constructor
  all_goals first
    | simpa [OrderedAt, BankAt, Machine.thread, Machine.mutex,
        SynchronizationRuntime.Machine.thread, SynchronizationRuntime.requiredLock,
        primaryBusy, secondaryBusy] using firstGood
    | (intro record member reason
       rcases member with old | rfl
       · exact traceGood record old reason
       · simp)

theorem ordered_step (cells occurrence actor state) (good : OrderedInvariant state) :
    OrderedInvariant (step .ordered (orderedRequest cells occurrence) actor state).2 := by
  cases actor with
  | first => exact ordered_first_step cells occurrence state good
  | second => exact ordered_second_step cells occurrence state good

theorem ordered_all_runs {cells occurrence schedule final}
    (run : TransitionSystem.Runs (Step .ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) schedule final) : OrderedInvariant final :=
  TransitionSystem.invariant (by rintro state actor next rfl good; exact ordered_step cells occurrence actor state good)
    (ordered_initial cells occurrence) run

theorem ordered_step_not_error (cells occurrence actor state) (good : OrderedInvariant state) (reason) :
    (step .ordered (orderedRequest cells occurrence) actor state).1 ≠ .error reason := by
  intro failed
  have tracked := step_failure_matches_status .ordered (orderedRequest cells occurrence) actor state good.1
  rw [failed, (ordered_step cells occurrence actor state good).1] at tracked
  cases tracked

theorem ordered_runSchedule_outcome (cells occurrence schedule state history) (good : OrderedInvariant state) :
    (runSchedule .ordered (orderedRequest cells occurrence) (schedule.map encodeActor) state history).outcome =
      .executed (execute .ordered (orderedRequest cells occurrence) schedule state) := by
  induction schedule generalizing state history with
  | nil => simp only [List.map_nil, runSchedule, withRunning, good.1, execute]
  | cons actor schedule induction =>
    have nextGood := ordered_step cells occurrence actor state good
    have noError := ordered_step_not_error cells occurrence actor state good
    cases actor with
    | first =>
      cases status : (step .ordered (orderedRequest cells occurrence) .first state).1
      all_goals try (exact False.elim (noError _ status))
      all_goals have later := (induction (step .ordered (orderedRequest cells occurrence) .first state).2
          (history ++ [stepAudit .ordered (orderedRequest cells occurrence) .first state
            (step .ordered (orderedRequest cells occurrence) .first state)]) nextGood)
      all_goals simpa only [runSchedule, List.map_cons, encodeActor, SynchronizationRuntime.decodeActor,
        withRunning, good.1, status, execute] using later
    | second =>
      cases status : (step .ordered (orderedRequest cells occurrence) .second state).1
      all_goals try (exact False.elim (noError _ status))
      all_goals have later := (induction (step .ordered (orderedRequest cells occurrence) .second state).2
          (history ++ [stepAudit .ordered (orderedRequest cells occurrence) .second state
            (step .ordered (orderedRequest cells occurrence) .second state)]) nextGood)
      all_goals simpa only [runSchedule, List.map_cons, encodeActor, SynchronizationRuntime.decodeActor,
        withRunning, good.1, status, execute] using later


end CWE.LockProgressRuntime

namespace CWE.LockProgressInterpretation

open LockProgressRuntime

theorem ordered_no_self_wait (state : Machine) (actor : Actor) (resource : Resource)
    (good : OrderedAt state actor) :
    ¬ ((state.thread actor).waiting = some resource ∧ owns state actor resource) := by
  rcases good with ⟨_, ⟨_, primaryHeld⟩, ⟨_, secondaryHeld⟩, pending⟩
  intro ⟨waiting, held⟩
  cases resource <;> rcases pending with empty | ⟨stage, pending⟩ | ⟨stage, pending⟩
  all_goals simp_all [owns]

theorem ordered_wait_cursor (state : Machine) (actor : Actor) (resource : Resource)
    (good : OrderedAt state actor) (waiting : (state.thread actor).waiting = some resource) :
    (state.thread actor).cursor = 0 ∨ (state.thread actor).cursor = 1 := by
  rcases good.2.2.2 with empty | ⟨stage, _⟩ | ⟨stage, _⟩
  · simp_all
  · exact Or.inl stage
  · exact Or.inr stage

theorem ordered_not_deadlocked (cells occurrence state)
    (good : OrderedInvariant state) :
    ¬ (progress (step .ordered) .ordered (orderedRequest cells occurrence)).Deadlocked state := by
  intro deadlocked
  have closed := two_actor_deadlocked _ _ deadlocked
  obtain ⟨⟨firstHolder, firstResource, firstDifferent, _, firstWaiting, firstNeeded, firstOwned⟩, _⟩ := closed .first
  obtain ⟨⟨secondHolder, secondResource, secondDifferent, _, secondWaiting, secondNeeded, secondOwned⟩, _⟩ := closed .second
  have firstHolderSecond : firstHolder = .second := by cases firstHolder <;> simp_all
  have secondHolderFirst : secondHolder = .first := by cases secondHolder <;> simp_all
  subst firstHolder
  subst secondHolder
  have firstGood := good.2.1 .first
  have secondGood := good.2.1 .second
  have firstStages := ordered_wait_cursor state .first firstResource firstGood firstWaiting.2
  have secondStages := ordered_wait_cursor state .second secondResource secondGood secondWaiting.2
  rcases firstStages with firstStage | firstStage
  all_goals rcases secondStages with secondStage | secondStage
  all_goals cases firstResource <;> cases secondResource
  all_goals simp_all [progress, nextCommand, code, Machine.thread, Machine.mutex,
    SynchronizationRuntime.Machine.thread, SynchronizationRuntime.requiredLock,
    owns, OrderedAt, BankAt]

theorem ordered_no_833 (cells occurrence) :
    ¬ Deadlock (progress (step .ordered) .ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := by
  rintro ⟨events, final, run, deadlocked⟩
  exact ordered_not_deadlocked cells occurrence final (ordered_all_runs run) deadlocked

theorem ordered_no_764 (cells occurrence) :
    ¬ MultipleLocks (accounting (step .ordered) (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := by
  rintro ⟨events, final, resource, actor, run, _, _, _, unexpected⟩
  have good := ordered_all_runs run
  have incompatible := ordered_no_self_wait final actor resource (good.2.1 actor)
  cases resource <;> exact incompatible (by
    simpa [accounting, acquireUnexpected, orderedRequest, Task.mechanism] using unexpected)

theorem ordered_no_765 (cells occurrence) :
    ¬ MultipleUnlocks (accounting (step .ordered) (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := by
  rintro ⟨events, final, resource, actor, run, _, _, _, unexpected⟩
  have good := ordered_all_runs run
  cases resource
  all_goals simp only [accounting, releaseUnexpected, orderedRequest, Task.mechanism] at unexpected
  all_goals obtain ⟨record, member, _, _, _, reason, failed⟩ := unexpected
  all_goals exact good.2.2 record member reason failed

end CWE.LockProgressInterpretation
