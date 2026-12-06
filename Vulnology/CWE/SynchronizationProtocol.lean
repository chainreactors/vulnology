import Vulnology.Theories.TransitionSystem

/-! A closed two-participant interleaving language. Enter-with-lock performs
real acquisition before opening an interval; leave-with-unlock closes it before
release. Plain enter/leave and explicit unlock allow missing/incorrect programs.
Writes use the value actually read on entry; atomics use the current value.
No synchronization is inferred from a log label or an asserted happens-before.
The finite actor/resource/lock vocabulary is an explicit language boundary. -/
namespace CWE.SynchronizationRuntime

inductive Actor where | first | second deriving DecidableEq
inductive Resource where | primary | secondary deriving DecidableEq
inductive Lock where | primary | secondary | firstPrivate | secondPrivate deriving DecidableEq
inductive Phase where | start | inside | releasedEarly | written | ended deriving DecidableEq
inductive Mode where
  | reference | missing | differentLocks | earlyRelease | missingRelease | wrongOwner | atomic | unsupported
  deriving DecidableEq

instance (property : Resource → Prop) [DecidablePred property] : Decidable (∃ resource, property resource) :=
  decidable_of_iff (property .primary ∨ property .secondary)
    ⟨fun cases => cases.elim (fun witness => ⟨.primary, witness⟩) (fun witness => ⟨.secondary, witness⟩),
      fun ⟨resource, witness⟩ => by cases resource <;> simp_all⟩

instance (property : Actor → Prop) [DecidablePred property] : Decidable (∀ actor, property actor) :=
  decidable_of_iff (property .first ∧ property .second)
    ⟨fun witnesses actor => by cases actor <;> simp_all,
      fun all => ⟨all .first, all .second⟩⟩

def requiredLock : Resource → Lock | .primary => .primary | .secondary => .secondary
def foreignLock : Resource → Lock | .primary => .secondary | .secondary => .primary
def privateLock : Actor → Lock | .first => .firstPrivate | .second => .secondPrivate
def other : Actor → Actor | .first => .second | .second => .first

structure Task where
  firstResource : Resource
  secondResource : Resource
  firstEnabled : Bool
  secondEnabled : Bool
  primaryExclusive : Bool
  secondaryExclusive : Bool
  deriving DecidableEq

def Task.target (task : Task) : Actor → Resource
  | .first => task.firstResource | .second => task.secondResource
def Task.enabled (task : Task) : Actor → Bool
  | .first => task.firstEnabled | .second => task.secondEnabled
def Task.required (task : Task) : Resource → Bool
  | .primary => task.primaryExclusive | .secondary => task.secondaryExclusive
def Task.shared (task : Task) (resource : Resource) : Prop :=
  task.firstEnabled = true ∧ task.secondEnabled = true ∧
    task.firstResource = resource ∧ task.secondResource = resource
instance (task : Task) (resource : Resource) : Decidable (task.shared resource) := by unfold Task.shared; infer_instance

structure Cells where
  primary : Nat
  secondary : Nat
  deriving DecidableEq
def Cells.read (cells : Cells) : Resource → Nat
  | .primary => cells.primary | .secondary => cells.secondary
def Cells.write (cells : Cells) (resource : Resource) (value : Nat) : Cells :=
  match resource with | .primary => { cells with primary := value } | .secondary => { cells with secondary := value }

structure Conflicts where
  primary : Bool
  secondary : Bool
  deriving DecidableEq
def Conflicts.at (conflicts : Conflicts) : Resource → Bool
  | .primary => conflicts.primary | .secondary => conflicts.secondary
def Conflicts.record (conflicts : Conflicts) (resource : Resource) (overlap : Bool) : Conflicts :=
  match resource with
  | .primary => { conflicts with primary := conflicts.primary || overlap }
  | .secondary => { conflicts with secondary := conflicts.secondary || overlap }

structure Thread where
  phase : Phase
  active : Option Resource
  held : Option Lock
  snapshot : Nat
  used : Bool
  attempted : Bool
  lockFailure : Bool
  opened : Option Nat
  closed : Option Nat
  deriving DecidableEq
abbrev fresh : Thread := ⟨.start, none, none, 0, false, false, false, none, none⟩

inductive Operation where
  | enterLocked (lock : Lock) (resource : Resource)
  | enter (resource : Resource)
  | write (resource : Resource)
  | leaveUnlock (resource : Resource) (lock : Lock)
  | leave (resource : Resource)
  | unlock (lock : Lock)
  | atomicIncrement (resource : Resource)
  | unsupported (opcode : Nat)
  deriving DecidableEq
structure Instruction where
  operation : Operation
  next : Phase
  deriving DecidableEq

/-- This is actual executable code generation, not a classification label.
The early-release program has four operations; the atomic program has one. -/
def instruction (mode : Mode) (actor : Actor) (resource : Resource) : Phase → Option Instruction
  | .ended => none
  | .start => some ⟨match mode with
      | .reference | .earlyRelease | .missingRelease | .wrongOwner => .enterLocked (requiredLock resource) resource
      | .missing => .enter resource
      | .differentLocks => .enterLocked (privateLock actor) resource
      | .atomic => .atomicIncrement resource
      | .unsupported => .unsupported 1,
      if mode = .atomic then .ended else .inside⟩
  | .inside => some ⟨if mode = .atomic ∨ mode = .unsupported then .unsupported 2
      else if mode = .earlyRelease then .unlock (requiredLock resource)
      else if mode = .wrongOwner then .unlock (foreignLock resource)
      else .write resource, if mode = .earlyRelease then .releasedEarly else .written⟩
  | .releasedEarly => some ⟨if mode = .earlyRelease then .write resource else .unsupported 2, .written⟩
  | .written => some ⟨if mode = .atomic ∨ mode = .unsupported then .unsupported 2
      else if mode = .missing ∨ mode = .earlyRelease ∨ mode = .missingRelease then .leave resource
      else .leaveUnlock resource (if mode = .differentLocks then privateLock actor else requiredLock resource), .ended⟩

inductive Failure where
  | unknownRequest | unknownTask | unknownCells | unsupportedActor | unsupportedPrimitive
  | inactiveParticipant | alreadyActive | alreadyHolding | outsideSection | wrongOwner | wrongResource
  deriving DecidableEq
inductive Status where | advanced | blocked | finished | error (reason : Failure) deriving DecidableEq

structure Record where
  tick : Nat
  actor : Actor
  operation : Option Operation
  status : Status
  acquired : Option Lock
  released : Option Lock
  deriving DecidableEq
structure Audit where
  occurrence : Option Nat
  tick : Option Nat
  actor : Option Actor
  status : Status
  deriving DecidableEq
structure Machine where
  first : Thread
  second : Thread
  cells : Cells
  conflicts : Conflicts
  clock : Nat
  trace : List Record
  failure : Option Failure
  deriving DecidableEq
def initial (cells : Cells) : Machine := ⟨fresh, fresh, cells, ⟨false, false⟩, 0, [], none⟩
def Machine.thread (state : Machine) : Actor → Thread
  | .first => state.first | .second => state.second
def Machine.setThread (state : Machine) (actor : Actor) (thread : Thread) : Machine :=
  match actor with | .first => { state with first := thread } | .second => { state with second := thread }

structure Move where
  thread : Thread
  cells : Cells
  conflicts : Conflicts
  status : Status
  acquired : Option Lock
  released : Option Lock
  deriving DecidableEq

def move (tick : Nat) (current otherThread : Thread) (cells : Cells) (conflicts : Conflicts)
    (code : Instruction) : Move := Id.run do
  let unchanged (status : Status) (thread := current) : Move := ⟨thread, cells, conflicts, status, none, none⟩
  let advanced (thread : Thread) (cells := cells) (conflicts := conflicts)
      (acquired := none) (released := none) : Move :=
    ⟨{ thread with phase := code.next }, cells, conflicts, .advanced, acquired, released⟩
  match code.operation with
  | .unsupported _ => return unchanged (.error .unsupportedPrimitive)
  | .enterLocked lock resource =>
    let attempted := { current with attempted := true }
    if current.active.isSome then return unchanged (.error .alreadyActive) attempted
    if current.held.isSome then return unchanged (.error .alreadyHolding) { attempted with lockFailure := true }
    if otherThread.held = some lock then return unchanged .blocked attempted
    return advanced { attempted with
      active := some resource
      held := some lock
      snapshot := cells.read resource
      used := true
      opened := some tick }
      cells (conflicts.record resource (decide (otherThread.active = some resource))) (some lock)
  | .enter resource =>
    if current.active.isSome then return unchanged (.error .alreadyActive)
    return advanced { current with
      active := some resource
      snapshot := cells.read resource
      used := true
      opened := some tick } cells (conflicts.record resource (decide (otherThread.active = some resource)))
  | .write resource =>
    if current.active ≠ some resource then return unchanged (.error .outsideSection)
    return advanced current (cells.write resource (current.snapshot + 1))
  | .leaveUnlock resource lock =>
    if current.active ≠ some resource then return unchanged (.error .wrongResource)
    if current.held ≠ some lock then return unchanged (.error .wrongOwner) { current with lockFailure := true }
    return advanced { current with active := none, held := none, closed := some tick } cells conflicts none (some lock)
  | .leave resource =>
    if current.active ≠ some resource then return unchanged (.error .wrongResource)
    return advanced { current with active := none, closed := some tick }
  | .unlock lock =>
    if current.held ≠ some lock then return unchanged (.error .wrongOwner) { current with lockFailure := true }
    return advanced { current with held := none } cells conflicts none (some lock)
  | .atomicIncrement resource =>
    if current.active.isSome then return unchanged (.error .alreadyActive)
    if current.held.isSome then return unchanged (.error .alreadyHolding) { current with lockFailure := true }
    return advanced { current with used := true, attempted := true, opened := some tick, closed := some tick }
      (cells.write resource (cells.read resource + 1))
      (conflicts.record resource (decide (otherThread.active = some resource)))

def activeStep (mode : Mode) (task : Task) (actor : Actor) (state : Machine) : Status × Machine :=
  let current := state.thread actor
  let code := instruction mode actor (task.target actor) current.phase
  let output : Move := if task.enabled actor = false then
      ⟨current, state.cells, state.conflicts, .error .inactiveParticipant, none, none⟩
    else match code with
      | none => ⟨current, state.cells, state.conflicts, .finished, none, none⟩
      | some code => move state.clock current (state.thread (other actor)) state.cells state.conflicts code
  let next := state.setThread actor output.thread
  let called := if task.enabled actor = false then none else code.map Instruction.operation
  (output.status, { next with
    cells := output.cells
    conflicts := output.conflicts
    clock := state.clock + 1
    failure := match output.status with | .error reason => some reason | _ => none
    trace := state.trace ++
      [⟨state.clock, actor, called, output.status, output.acquired, output.released⟩] })

/-- The first error halts the actual machine. Later typed scheduling attempts
return the same error with no action, clock tick, trace record or state change.
This agrees with raw schedule execution stopping at its first error. -/
def step (mode : Mode) (task : Task) (actor : Actor) (state : Machine) : Status × Machine :=
  match state.failure with
  | some reason => (.error reason, state)
  | none => activeStep mode task actor state

abbrev Step (mode : Mode) (task : Task) : Machine → Actor → Machine → Prop :=
  fun before actor after => after = (step mode task actor before).2

def execute (mode : Mode) (task : Task) : List Actor → Machine → Machine
  | [], state => state
  | actor :: schedule, state => execute mode task schedule (step mode task actor state).2

theorem execute_runs (mode task schedule state) :
    TransitionSystem.Runs (Step mode task) state schedule (execute mode task schedule state) := by
  induction schedule generalizing state with
  | nil => exact .nil _
  | cons actor schedule induction => exact .cons rfl (induction _)

theorem runs_execute {mode task state schedule final}
    (run : TransitionSystem.Runs (Step mode task) state schedule final) :
    final = execute mode task schedule state := by
  induction run with
  | nil => rfl
  | @cons s t u actor schedule move run induction =>
    change t = (step mode task actor s).2 at move
    simpa only [execute, move] using induction

structure Request where
  occurrence : Nat
  task : Task
  cells : Cells
  deriving DecidableEq
inductive Outcome where
  | executed (state : Machine)
  | error (reason : Failure) (retained : Option Machine)
  deriving DecidableEq
structure Output where
  outcome : Outcome
  audit : List Audit
  deriving DecidableEq

def decodeActor : Nat → Except Failure Actor
  | 0 => .ok .first | 1 => .ok .second | _ => .error .unsupportedActor

/-- The raw schedule API stops on errors, retaining the exact partial state
and error audit. A blocked mutex is a real unsuccessful acquisition attempt,
not an error or a completed access. Schedule exhaustion does not mean threads
are complete; their actual phases and still-owned locks remain in the result. -/
def runSchedule (mode : Mode) (request : Request) :
    List Nat → Machine → List Audit → Output
  | [], state, history => ⟨.executed state, history⟩
  | actorId :: schedule, state, history =>
    match decodeActor actorId with
    | .error reason => ⟨.error reason (some state), history ++
        [⟨some request.occurrence, some state.clock, none, .error reason⟩]⟩
    | .ok actor =>
      let output := step mode request.task actor state
      let audit := history ++ [⟨some request.occurrence, some state.clock, some actor, output.1⟩]
      match output.1 with
      | .error reason => ⟨.error reason (some output.2), audit⟩
      | .advanced | .blocked | .finished => runSchedule mode request schedule output.2 audit

def perform (mode : Mode) (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  match available with
  | none => ⟨.error .unknownRequest none, history ++ [⟨none, none, none, .error .unknownRequest⟩]⟩
  | some request => runSchedule mode request schedule (initial request.cells) history

theorem runSchedule_preserves_history (mode request schedule state history) :
    ∃ suffix, (runSchedule mode request schedule state history).audit = history ++ suffix := by
  induction schedule generalizing state history with
  | nil => exact ⟨[], by simp [runSchedule]⟩
  | cons actorId schedule induction =>
    cases decoded : decodeActor actorId with
    | error reason => exact ⟨[⟨some request.occurrence, some state.clock, none, .error reason⟩], by simp [runSchedule, decoded]⟩
    | ok actor =>
      cases status : (step mode request.task actor state).1 with
      | error reason => exact ⟨[⟨some request.occurrence, some state.clock, some actor, .error reason⟩],
          by simp [runSchedule, decoded, status]⟩
      | advanced | blocked | finished =>
        obtain ⟨suffix, equation⟩ := induction (step mode request.task actor state).2
          (history ++ [⟨some request.occurrence, some state.clock, some actor, (step mode request.task actor state).1⟩])
        exact ⟨_ :: suffix, by simpa [runSchedule, decoded, status, List.append_assoc] using equation⟩

theorem perform_preserves_history (mode available schedule history) :
    ∃ suffix, (perform mode available schedule history).audit = history ++ suffix := by
  cases available with
  | none => exact ⟨_, rfl⟩
  | some request => exact runSchedule_preserves_history mode request schedule _ history

theorem step_clock_is_execution (mode task actor state) (running : state.failure = none) :
    (step mode task actor state).2.clock = state.clock + 1 := by simp [step, running, activeStep]

theorem halted_step_has_no_effect (mode task actor state reason) (halted : state.failure = some reason) :
    step mode task actor state = (.error reason, state) := by simp [step, halted]

inductive ObservationFailure where
  | unknownRequest | unknownTask | unknownCells | unknownOutput | unknownState | requestMismatch | executionMismatch
  deriving DecidableEq
structure ObservedRequest where
  occurrence : Nat
  task : Option Task
  cells : Option Cells
  deriving DecidableEq
inductive ObservationAudit where | observed | error (reason : ObservationFailure) deriving DecidableEq

def audited {α : Type} (occurrence : Nat) (result : Except ObservationFailure α)
    (history : List (Nat × ObservationAudit)) : Except ObservationFailure α × List (Nat × ObservationAudit) :=
  (result, history ++ [(occurrence, match result with | .ok _ => .observed | .error reason => .error reason)])

def interpretRequest (observed : Option ObservedRequest) : Except ObservationFailure Request :=
  match observed with
  | none => .error .unknownRequest
  | some request => match request.task, request.cells with
    | none, _ => .error .unknownTask
    | _, none => .error .unknownCells
    | some task, some cells => .ok ⟨request.occurrence, task, cells⟩

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  let result := match interpretRequest observed with
    | .error reason => .error reason
    | .ok request => if request.occurrence = occurrence then .ok request else .error .requestMismatch
  audited occurrence result history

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
  audited request.occurrence (interpretExecution mode request schedule runtimeHistory observed) history

end CWE.SynchronizationRuntime
