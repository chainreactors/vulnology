import Vulnology.CWE.SynchronizationProtocol
import Vulnology.CWE.LockProgressModel

/-! A small composition of the existing synchronization operation interpreter.
Each physical mutex/resource bank reuses its actual Thread, Machine and move.
The outer program counter permits nested acquisition of distinct banks. Pool
operations have explicit counting semantics; they are never translated to mutex
calls. A pending blocking call is invoked once, regardless of scheduling polls. -/
namespace CWE.LockProgressRuntime

abbrev Actor := SynchronizationRuntime.Actor
abbrev Resource := SynchronizationRuntime.Resource
abbrev Status := SynchronizationRuntime.Status
abbrev Failure := SynchronizationRuntime.Failure
abbrev Cells := SynchronizationRuntime.Cells
open SynchronizationRuntime (requiredLock other)

inductive Mechanism where | mutex | countingPool deriving DecidableEq
inductive Command where
  | acquire (resource : Resource)
  | release (resource : Resource)
  | increment (resource : Resource)
  | unsupported (opcode : Nat)
  deriving DecidableEq
inductive Mode where
  | ordered | circular | doubleAcquire | doubleRelease | twoRounds
  | poolDoubleAcquire | poolDoubleRelease | unsupported
  deriving DecidableEq

def code (mode : Mode) (actor : Actor) : List Command :=
  match mode with
  | .ordered => [.acquire .primary, .acquire .secondary, .increment .primary,
      .release .secondary, .release .primary]
  | .circular => match actor with
      | .first => [.acquire .primary, .acquire .secondary, .release .secondary, .release .primary]
      | .second => [.acquire .secondary, .acquire .primary, .release .primary, .release .secondary]
  | .doubleAcquire | .poolDoubleAcquire => [.acquire .primary, .acquire .primary, .release .primary]
  | .doubleRelease | .poolDoubleRelease => [.acquire .primary, .release .primary, .release .primary]
  | .twoRounds => [.acquire .primary, .release .primary, .acquire .primary, .release .primary]
  | .unsupported => [.unsupported 99]

structure Task where
  firstEnabled : Bool
  secondEnabled : Bool
  primaryCritical : Bool
  secondaryCritical : Bool
  primaryMechanism : Mechanism
  secondaryMechanism : Mechanism
  primaryCapacity : Nat
  secondaryCapacity : Nat
  deriving DecidableEq

def Task.enabled (task : Task) : Actor → Bool
  | .first => task.firstEnabled | .second => task.secondEnabled
def Task.critical (task : Task) : Resource → Bool
  | .primary => task.primaryCritical | .secondary => task.secondaryCritical
def Task.mechanism (task : Task) : Resource → Mechanism
  | .primary => task.primaryMechanism | .secondary => task.secondaryMechanism
def Task.capacity (task : Task) : Resource → Nat
  | .primary => task.primaryCapacity | .secondary => task.secondaryCapacity

/-- Independent host approval for this whole resource-use/control-flow occurrence.
Two legitimate rounds carry allowance two, not a hard-coded global count one. -/
structure Allowance where
  firstAcquire : Cells
  secondAcquire : Cells
  firstRelease : Cells
  secondRelease : Cells
  deriving DecidableEq

def Allowance.acquire (approved : Allowance) (resource : Resource) : Actor → Nat
  | .first => approved.firstAcquire.read resource | .second => approved.secondAcquire.read resource
def Allowance.release (approved : Allowance) (resource : Resource) : Actor → Nat
  | .first => approved.firstRelease.read resource | .second => approved.secondRelease.read resource

structure Request where
  occurrence : Nat
  task : Task
  cells : Cells
  allowance : Allowance
  deriving DecidableEq

structure Thread where
  cursor : Nat
  waiting : Option Resource
  acquires : Cells
  releases : Cells
  deriving DecidableEq
abbrev fresh : Thread := ⟨0, none, ⟨0, 0⟩, ⟨0, 0⟩⟩
structure Pool where
  available : Nat
  firstHeld : Nat
  secondHeld : Nat
  deriving DecidableEq

def Pool.held (pool : Pool) : Actor → Nat
  | .first => pool.firstHeld | .second => pool.secondHeld
def Pool.setHeld (pool : Pool) (actor : Actor) (count : Nat) : Pool :=
  match actor with | .first => { pool with firstHeld := count } | .second => { pool with secondHeld := count }
inductive Anomaly where | duplicateSelfLock | poolOverCapacity deriving DecidableEq
structure Record where
  execution : SynchronizationRuntime.Record
  command : Option Command
  invoked : Bool
  poolBefore : Option Nat
  poolAfter : Option Nat
  anomaly : Option Anomaly
  deriving DecidableEq
structure Audit where
  execution : SynchronizationRuntime.Audit
  command : Option Command
  anomaly : Option Anomaly
  deriving DecidableEq
structure Machine where
  first : Thread
  second : Thread
  primaryMutex : SynchronizationRuntime.Machine
  secondaryMutex : SynchronizationRuntime.Machine
  primaryPool : Pool
  secondaryPool : Pool
  clock : Nat
  trace : List Record
  failure : Option Failure
  deriving DecidableEq

def initial (request : Request) : Machine :=
  ⟨fresh, fresh, SynchronizationRuntime.initial request.cells, SynchronizationRuntime.initial request.cells,
    ⟨request.task.primaryCapacity, 0, 0⟩, ⟨request.task.secondaryCapacity, 0, 0⟩, 0, [], none⟩
def Machine.thread (state : Machine) : Actor → Thread
  | .first => state.first | .second => state.second
def Machine.setThread (state : Machine) (actor : Actor) (thread : Thread) : Machine :=
  match actor with | .first => { state with first := thread } | .second => { state with second := thread }
def Machine.mutex (state : Machine) : Resource → SynchronizationRuntime.Machine
  | .primary => state.primaryMutex | .secondary => state.secondaryMutex
def Machine.setMutex (state : Machine) (resource : Resource) (bank : SynchronizationRuntime.Machine) : Machine :=
  match resource with | .primary => { state with primaryMutex := bank } | .secondary => { state with secondaryMutex := bank }
def Machine.pool (state : Machine) : Resource → Pool
  | .primary => state.primaryPool | .secondary => state.secondaryPool
def Machine.setPool (state : Machine) (resource : Resource) (pool : Pool) : Machine :=
  match resource with | .primary => { state with primaryPool := pool } | .secondary => { state with secondaryPool := pool }
def Machine.value (state : Machine) (resource : Resource) : Nat := (state.mutex resource).cells.read resource

def nextCommand (mode : Mode) (actor : Actor) (state : Machine) : Option Command :=
  (code mode actor)[(state.thread actor).cursor]?

structure Effect where
  state : Machine
  status : Status
  operation : Option SynchronizationRuntime.Operation
  acquired : Option SynchronizationRuntime.Lock
  released : Option SynchronizationRuntime.Lock
  poolBefore : Option Nat
  poolAfter : Option Nat
  anomaly : Option Anomaly
  deriving DecidableEq

/-- Only binary-mutex operations use the old mutex primitive. A duplicate call
on a non-recursive self-owned mutex blocks explicitly without a new acquisition.
All other acquisition/release and protected write effects use the old move. -/
def mutexEffect (state : Machine) (actor : Actor) (resource : Resource) (command : Command) : Effect :=
  let bank := state.mutex resource
  let current := bank.thread actor
  let primitive := match command with
    | .acquire _ => SynchronizationRuntime.Operation.enterLocked (requiredLock resource) resource
    | .release _ => SynchronizationRuntime.Operation.leaveUnlock resource (requiredLock resource)
    | .increment _ => SynchronizationRuntime.Operation.write resource
    | .unsupported opcode => SynchronizationRuntime.Operation.unsupported opcode
  let instruction : SynchronizationRuntime.Instruction :=
    ⟨primitive, if command = .release resource then .start else .inside⟩
  let duplicate := command = .acquire resource ∧ current.held = some (requiredLock resource)
  let moved : SynchronizationRuntime.Move := if duplicate then
      ⟨current, bank.cells, bank.conflicts, .blocked, none, none⟩
    else SynchronizationRuntime.move state.clock current (bank.thread (other actor)) bank.cells bank.conflicts instruction
  let bankRecord : SynchronizationRuntime.Record :=
    ⟨state.clock, actor, some primitive, moved.status, moved.acquired, moved.released⟩
  let bankNext := bank.setThread actor moved.thread
  let updated := { bankNext with
    cells := moved.cells, conflicts := moved.conflicts
    clock := state.clock + 1, trace := bank.trace ++ [bankRecord]
    failure := match moved.status with | .error reason => some reason | _ => none }
  ⟨state.setMutex resource updated, moved.status, some primitive, moved.acquired, moved.released,
    none, none, if duplicate then some .duplicateSelfLock else none⟩

/-- Counting-pool acquire actually removes an available permit; release actually
adds one. Capacity includes available and held permits, so an unowned post is
retained as an anomaly even while another participant still holds a permit. -/
def poolEffect (task : Task) (state : Machine) (actor : Actor) (resource : Resource)
    (command : Command) : Effect :=
  let pool := state.pool resource
  match command with
  | .acquire _ => if pool.available = 0 then
      ⟨state, .blocked, none, none, none, some pool.available, some pool.available, none⟩
    else
      let updated := (pool.setHeld actor (pool.held actor + 1))
      let after := { updated with available := pool.available - 1 }
      ⟨state.setPool resource after, .advanced, none, some (requiredLock resource), none,
        some pool.available, some after.available, none⟩
  | .release _ =>
      let updated := pool.setHeld actor (pool.held actor - 1)
      let after := { updated with available := pool.available + 1 }
      ⟨state.setPool resource after, .advanced, none, none,
        if pool.held actor > 0 then some (requiredLock resource) else none,
        some pool.available, some after.available,
        if after.available + after.firstHeld + after.secondHeld > task.capacity resource
          then some .poolOverCapacity else none⟩
  | .increment _ | .unsupported _ =>
      ⟨state, .error .unsupportedPrimitive, none, none, none, some pool.available, some pool.available, none⟩

def Command.resource : Command → Option Resource
  | .acquire resource | .release resource | .increment resource => some resource
  | .unsupported _ => none

def activeStep (mode : Mode) (request : Request) (actor : Actor) (state : Machine) : Status × Machine := Id.run do
  let current := state.thread actor
  let command := nextCommand mode actor state
  let pendingMismatch := current.waiting.isSome ∧ command ≠ current.waiting.map Command.acquire
  let effect : Effect := if request.task.enabled actor = false then
      ⟨state, .error .inactiveParticipant, none, none, none, none, none, none⟩
    else if pendingMismatch then
      ⟨state, .error .wrongResource, none, none, none, none, none, none⟩
    else match command with
      | none => ⟨state, .finished, none, none, none, none, none, none⟩
      | some (.unsupported _) => ⟨state, .error .unsupportedPrimitive, none, none, none, none, none, none⟩
      | some command => match command.resource with
          | none => ⟨state, .error .unsupportedPrimitive, none, none, none, none, none, none⟩
          | some resource => match request.task.mechanism resource with
              | .mutex => mutexEffect state actor resource command
              | .countingPool => poolEffect request.task state actor resource command
  let invoked := request.task.enabled actor && !(decide pendingMismatch) &&
    (match command with | some (.acquire _) => current.waiting.isNone | some _ => true | none => false)
  let acquires := match command with
    | some (.acquire resource) => if invoked then current.acquires.write resource (current.acquires.read resource + 1) else current.acquires
    | _ => current.acquires
  let releases := match command with
    | some (.release resource) => if invoked then current.releases.write resource (current.releases.read resource + 1) else current.releases
    | _ => current.releases
  let updated := { current with
    acquires := acquires, releases := releases
    cursor := if effect.status = .advanced then current.cursor + 1 else current.cursor
    waiting := match command, effect.status with
      | some (.acquire resource), .blocked => some resource
      | _, .advanced | _, .finished => none
      | _, _ => current.waiting }
  let next := effect.state.setThread actor updated
  let record : Record := ⟨⟨state.clock, actor, effect.operation, effect.status, effect.acquired, effect.released⟩,
    command, invoked, effect.poolBefore, effect.poolAfter, effect.anomaly⟩
  return (effect.status, { next with
    clock := state.clock + 1, trace := state.trace ++ [record]
    failure := match effect.status with | .error reason => some reason | _ => none })

def step (mode : Mode) (request : Request) (actor : Actor) (state : Machine) : Status × Machine :=
  match state.failure with
  | some reason => (.error reason, state)
  | none => activeStep mode request actor state
abbrev Step (mode : Mode) (request : Request) : Machine → Actor → Machine → Prop :=
  fun before actor after => after = (step mode request actor before).2

def execute (mode : Mode) (request : Request) : List Actor → Machine → Machine
  | [], state => state
  | actor :: schedule, state => execute mode request schedule (step mode request actor state).2

theorem execute_runs (mode request schedule state) :
    TransitionSystem.Runs (Step mode request) state schedule (execute mode request schedule state) := by
  induction schedule generalizing state with
  | nil => exact .nil _
  | cons actor schedule induction => exact .cons rfl (induction _)

theorem runs_execute {mode request state schedule final}
    (run : TransitionSystem.Runs (Step mode request) state schedule final) :
    final = execute mode request schedule state := by
  induction run with
  | nil => rfl
  | @cons s t u actor schedule move run induction =>
    change t = (step mode request actor s).2 at move
    simpa only [execute, move] using induction

inductive Outcome where
  | executed (state : Machine)
  | error (reason : Failure) (retained : Option Machine)
  deriving DecidableEq
structure Output where
  outcome : Outcome
  audit : List Audit
  deriving DecidableEq

/-- A halted step propagates its error without executing a command or emitting
a new trace record. Never reattribute an old trace anomaly to the next actor. -/
def stepAudit (mode : Mode) (request : Request) (actor : Actor) (state : Machine)
    (output : Status × Machine) : Audit :=
  ⟨⟨some request.occurrence, some state.clock, some actor, output.1⟩,
    if state.failure.isSome then none else nextCommand mode actor state,
    if state.failure.isSome then none else output.2.trace.getLast?.bind Record.anomaly⟩

/-- The raw scheduling boundary propagates the first failure before inspecting
any new schedule, including an empty one. The continuation cannot execute or
decode an actor, alter the partial state, or append audit to a halted machine. -/
def withRunning (state : Machine) (history : List Audit) (run : Unit → Output) : Output :=
  match state.failure with
  | some reason => ⟨.error reason (some state), history⟩
  | none => run ()

def runSchedule (mode : Mode) (request : Request) : List Nat → Machine → List Audit → Output
  | [], state, history => withRunning state history (fun _ => ⟨.executed state, history⟩)
  | actorId :: schedule, state, history => withRunning state history (fun _ =>
    match SynchronizationRuntime.decodeActor actorId with
    | .error reason => ⟨.error reason (some { state with failure := some reason }), history ++ [⟨⟨some request.occurrence, some state.clock, none, .error reason⟩, none, none⟩]⟩
    | .ok actor =>
      let output := step mode request actor state
      let audit := history ++ [stepAudit mode request actor state output]
      match output.1 with
      | .error reason => ⟨.error reason (some output.2), audit⟩
      | .advanced | .blocked | .finished => runSchedule mode request schedule output.2 audit)

def perform (mode : Mode) (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  match available with
  | none => ⟨.error .unknownRequest none, history ++ [⟨⟨none, none, none, .error .unknownRequest⟩, none, none⟩]⟩
  | some request => runSchedule mode request schedule (initial request) history

theorem halted_step_has_no_effect (mode request actor state reason) (halted : state.failure = some reason) :
    step mode request actor state = (.error reason, state) := by simp [step, halted]

theorem halted_schedule_has_no_effect (mode request schedule state history reason)
    (halted : state.failure = some reason) :
    runSchedule mode request schedule state history = ⟨.error reason (some state), history⟩ := by
  cases schedule <;> simp only [runSchedule, withRunning, halted]

theorem runSchedule_preserves_history (mode request schedule state history) :
    ∃ suffix, (runSchedule mode request schedule state history).audit = history ++ suffix := by
  induction schedule generalizing state history with
  | nil => cases halted : state.failure <;> exact ⟨[], by simp [runSchedule, withRunning, halted]⟩
  | cons actorId schedule induction =>
    cases halted : state.failure with
    | some reason => exact ⟨[], by simp [runSchedule, withRunning, halted]⟩
    | none =>
      cases decoded : SynchronizationRuntime.decodeActor actorId with
      | error reason => exact ⟨[⟨⟨some request.occurrence, some state.clock, none, .error reason⟩, none, none⟩], by simp [runSchedule, withRunning, halted, decoded]⟩
      | ok actor =>
        cases status : (step mode request actor state).1 with
        | error reason => exact ⟨[stepAudit mode request actor state (step mode request actor state)],
            by simp [runSchedule, withRunning, halted, decoded, status]⟩
        | advanced | blocked | finished =>
          obtain ⟨suffix, equation⟩ := induction (step mode request actor state).2
            (history ++ [stepAudit mode request actor state (step mode request actor state)])
          exact ⟨_ :: suffix, by simpa [runSchedule, withRunning, halted, decoded, status, List.append_assoc] using equation⟩

theorem perform_preserves_history (mode available schedule history) :
    ∃ suffix, (perform mode available schedule history).audit = history ++ suffix := by
  cases available with
  | none => exact ⟨_, rfl⟩
  | some request => exact runSchedule_preserves_history mode request schedule _ history

abbrev ObservationFailure := SynchronizationRuntime.ObservationFailure
abbrev ObservationAudit := SynchronizationRuntime.ObservationAudit
structure ApprovedTask where
  task : Task
  allowance : Allowance
  deriving DecidableEq
structure ObservedRequest where
  occurrence : Nat
  task : Option ApprovedTask
  cells : Option Cells
  deriving DecidableEq

def interpretRequest (observed : Option ObservedRequest) : Except ObservationFailure Request :=
  match observed with
  | none => .error .unknownRequest
  | some request => match request.task, request.cells with
    | none, _ => .error .unknownTask
    | _, none => .error .unknownCells
    | some approved, some cells => .ok ⟨request.occurrence, approved.task, cells, approved.allowance⟩

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  let result := match interpretRequest observed with
    | .error reason => .error reason
    | .ok request => if request.occurrence = occurrence then .ok request else .error .requestMismatch
  SynchronizationRuntime.audited occurrence result history

structure ObservedExecution where
  request : Request
  schedule : List Nat
  output : Option Output
  deriving DecidableEq

def interpretExecution (mode : Mode) (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) : Except ObservationFailure Output :=
  match observed with
  | none => .error .unknownOutput
  | some evidence =>
    if evidence.request ≠ request ∨ evidence.schedule ≠ schedule then .error .requestMismatch
    else match evidence.output with
      | none => .error .unknownState
      | some output => if output = perform mode (some request) schedule runtimeHistory then .ok output
        else .error .executionMismatch

def observeExecution (mode : Mode) (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  SynchronizationRuntime.audited request.occurrence
    (interpretExecution mode request schedule runtimeHistory observed) history

def encodeActor : Actor → Nat | .first => 0 | .second => 1

theorem step_failure_matches_status (mode request actor state) (running : state.failure = none) :
    (step mode request actor state).2.failure =
      match (step mode request actor state).1 with | .error reason => some reason | _ => none := by
  simp only [step, running]
  rfl


abbrev mutexTask : Task := ⟨true, true, true, true, .mutex, .mutex, 1, 1⟩
abbrev onceAllowance : Allowance := ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩
def orderedRequest (cells : Cells) (occurrence : Nat) : Request :=
  ⟨occurrence, mutexTask, cells, onceAllowance⟩

end CWE.LockProgressRuntime
