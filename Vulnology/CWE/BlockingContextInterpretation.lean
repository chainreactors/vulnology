import Vulnology.CWE.BlockingContext
import Vulnology.CWE.SynchronizationProtocol

/-! The first executable adapter is synchronous mutex acquisition. It reuses
the original operation/step directly. The fixed callback is first; second
supplies environment actions. An independently approved context identifies the
event-loop actor, and actual event identity establishes inline/worker separation.
Trace actor count and a placement label cannot establish that separation. -/
namespace CWE.BlockingContext

open SynchronizationRuntime

inductive ProgressModel where | nonblocking | blockingPermitted deriving DecidableEq
inductive ThreadModel where | singleLoopThread | multipleLoopThreads deriving DecidableEq
inductive Placement where | inlineLoop | worker deriving DecidableEq
structure Design where
  progress : ProgressModel
  threading : ThreadModel
  loopActor : Actor
  placement : Placement
  deriving DecidableEq

/-- This finite adapter binds one actual fixed callback source to first. The
other original participant supplies environmental actions. A caller cannot
move this source by changing a placement label. -/
def sourceActor : Actor := .first

def invoked (mode : Mode) (task : Task) (_context : Design) (code : Mode)
    (before : Machine) (event : Actor) (after : Machine) : Prop :=
  code = mode ∧ event = sourceActor ∧ before.failure = none ∧ task.enabled event = true ∧
    ∃ record : Record, after.trace = before.trace ++ [record] ∧ record.actor = event ∧
      ∃ instructionCode, instruction mode event (task.target event) (before.thread event).phase = some instructionCode ∧
        record.operation = some instructionCode.operation

def blocks (implementation : Mode → Task → Actor → Machine → Status × Machine)
    (mode : Mode) (task : Task) (context : Design) (code : Mode)
    (before : Machine) (event : Actor) (after : Machine) : Prop :=
  invoked mode task context code before event after ∧
    (implementation mode task event before).1 = .blocked ∧
    ∃ record : Record, after.trace = before.trace ++ [record] ∧ record.status = .blocked ∧
      ∃ lock resource, record.operation = some (.enterLocked lock resource) ∧
        (before.thread (other event)).held = some lock

def interpretation (implementation : Mode → Task → Actor → Machine → Status × Machine)
    (mode : Mode) (task : Task) : NonblockingContext Machine Actor Design Mode where
  step := fun before event after => after = (implementation mode task event before).2
  usesNonblockingModel := fun context => context.progress = .nonblocking
  reliesOnSingleThread := fun context => context.threading = .singleLoopThread
  containsCode := fun _ code => code = mode
  invokedOnLoop := fun context code before event after =>
    event = context.loopActor ∧ invoked mode task context code before event after
  canBlock := blocks implementation mode task

theorem worker_offload_excludes_1322 (implementation mode task context initial)
    (outside : sourceActor ≠ context.loopActor) :
    ¬ BlockingCodeInNonblockingContext (interpretation implementation mode task) context initial := by
  rintro ⟨_,_,code,events,before,event,after,_,_,_,inline,_⟩
  change event = context.loopActor ∧ invoked mode task context code before event after at inline
  exact outside (inline.2.2.1.symm.trans inline.1)

theorem halted_does_not_invoke (mode task context code before event after reason)
    (halted : before.failure = some reason) : ¬ invoked mode task context code before event after := by
  rintro ⟨_,_,running,_⟩
  rw [halted] at running
  cases running

/-- In these actual programs every instruction either advances, finishes or
fails explicitly. No scheduling budget or absent next event is involved. -/
theorem atomic_step_never_blocks (task : Task) (actor : Actor) (state : Machine) :
    (step .atomic task actor state).1 ≠ .blocked := by
  cases halted : state.failure with
  | some reason => simp [step,halted]
  | none =>
    cases enabled : task.enabled actor
    · simp [step,halted,activeStep,enabled]
    · cases phase : (state.thread actor).phase
      all_goals simp [step,halted,activeStep,enabled,instruction,phase,move,Id.run]
      all_goals split <;> simp_all
      all_goals split <;> simp_all

theorem missing_step_never_blocks (task : Task) (actor : Actor) (state : Machine) :
    (step .missing task actor state).1 ≠ .blocked := by
  cases halted : state.failure with
  | some reason => simp [step,halted]
  | none =>
    cases enabled : task.enabled actor
    · simp [step,halted,activeStep,enabled]
    · cases phase : (state.thread actor).phase
      all_goals simp [step,halted,activeStep,enabled,instruction,phase,move,Id.run]
      all_goals split <;> simp_all

theorem no_status_block_excludes_1322 (mode task context initial)
    (never : ∀ actor state, (step mode task actor state).1 ≠ .blocked) :
    ¬ BlockingCodeInNonblockingContext (interpretation step mode task) context initial := by
  rintro ⟨_,_,_,_,before,event,_,_,_,_,_,blocked⟩
  exact never event before blocked.2.1

theorem atomic_all_states_and_schedules_safe (task context initial) :
    ¬ BlockingCodeInNonblockingContext (interpretation step .atomic task) context initial :=
  no_status_block_excludes_1322 .atomic task context initial (atomic_step_never_blocks task)

theorem missing_all_states_and_schedules_safe (task context initial) :
    ¬ BlockingCodeInNonblockingContext (interpretation step .missing task) context initial :=
  no_status_block_excludes_1322 .missing task context initial (missing_step_never_blocks task)

inductive DesignFailure where
  | unknownDesign | unknownProgressModel | unknownThreadModel | unknownLoopActor
  | unknownPlacement | designMismatch
  deriving DecidableEq
structure ObservedDesign where
  progress : Option ProgressModel
  threading : Option ThreadModel
  loopActor : Option Actor
  placement : Option Placement
  deriving DecidableEq

def observedDesign (design : Design) : ObservedDesign :=
  ⟨some design.progress,some design.threading,some design.loopActor,some design.placement⟩

def interpretDesign (expected : Design) (observed : Option ObservedDesign) : Except DesignFailure Design :=
  match observed with
  | none => .error .unknownDesign
  | some evidence => match evidence.progress,evidence.threading,evidence.loopActor,evidence.placement with
    | none,_,_,_ => .error .unknownProgressModel
    | _,none,_,_ => .error .unknownThreadModel
    | _,_,none,_ => .error .unknownLoopActor
    | _,_,_,none => .error .unknownPlacement
    | some progress,some threading,some loopActor,some placement =>
      let actual : Design := ⟨progress,threading,loopActor,placement⟩
      if actual = expected then .ok actual else .error .designMismatch

abbrev DesignHistory := List (Nat × Except DesignFailure Unit)
def observeDesign (occurrence : Nat) (expected : Design) (observed : Option ObservedDesign)
    (history : DesignHistory) : Except DesignFailure Design × DesignHistory :=
  let result := interpretDesign expected observed
  (result,history ++ [(occurrence,match result with | .ok _ => .ok () | .error reason => .error reason)])

theorem every_design_failure_is_logged (occurrence expected observed history reason)
    (failed : interpretDesign expected observed = .error reason) :
    observeDesign occurrence expected observed history =
      (.error reason,history ++ [(occurrence,.error reason)]) := by simp [observeDesign,failed]

end CWE.BlockingContext
