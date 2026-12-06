import Vulnology.CWE.RaceExecution
import Vulnology.CWE.CWE663ConcurrentNonReentrantCall
import Vulnology.CWE.CWE1265UnintendedNestedInvocation

/-! A finite executable call language. Function bodies and PCs create actual
calls and state effects; input ticks cannot invent parent edges. Context IDs
carry provenance, not a two-thread scheduler. Sensitive functions really use a
shared non-local snapshot across steps; local code only changes frame storage.
The generic RaceExecution interpreter owns iteration and first-error stopping. -/
namespace CWE.ReentrantCallRuntime

inductive Function where | driver | sensitive | replacement | callback | bridge | localCode deriving DecidableEq
inductive Resource where | primary | secondary deriving DecidableEq
inductive Route where | direct | deep | sameFunction | localOnly | noCall | unknownFunction | unknownResource deriving DecidableEq
structure Program where
  guarded : Bool
  route : Route
  believesReentrant : Bool
  assumesUnchanged : Bool
  restoreAfter : Bool
  deriving DecidableEq
structure Cells where
  primary : Nat
  secondary : Nat
  deriving DecidableEq
def Cells.read (cells : Cells) : Resource → Nat
  | .primary => cells.primary | .secondary => cells.secondary
def Cells.write (cells : Cells) (resource : Resource) (value : Nat) : Cells :=
  match resource with | .primary => {cells with primary := value} | .secondary => {cells with secondary := value}

/-- Immutable invocation identity is separate from its mutable activation. -/
structure Invocation where
  id : Nat
  parent : Option Nat
  context : Nat
  function : Function
  resource : Resource
  depth : Nat
  deriving DecidableEq
structure Activation where
  invocation : Invocation
  pc : Nat
  localValue : Nat
  live : Bool
  deriving DecidableEq
inductive Event where | tick (frame : Option Nat) | unsupported (opcode : Nat) deriving DecidableEq
inductive Failure where
  | unknownFrame | inactiveFrame | wrongFrame | unknownFunction | unknownResource
  | duplicateFrame | protectedState | pastEnd | unsupportedPrimitive
  deriving DecidableEq
inductive Status where | advanced | error (reason : Failure) deriving DecidableEq
structure Machine where
  cells : Cells
  scratch : Cells
  frames : List Activation
  nextId : Nat
  clock : Nat
  trace : List (Nat × Event × Status)
  failure : Option Failure
  deriving DecidableEq

def lookup (state : Machine) (id : Nat) : Option Activation :=
  state.frames.find? fun frame => frame.invocation.id == id
def known (state : Machine) (frame : Invocation) : Prop :=
  (lookup state frame.id).map Activation.invocation = some frame
def active (state : Machine) (frame : Invocation) : Prop :=
  (lookup state frame.id).map (fun activation => (activation.invocation,activation.live)) = some (frame,true)
instance (state frame) : Decidable (known state frame) := by unfold known; infer_instance
instance (state frame) : Decidable (active state frame) := by unfold active; infer_instance
def current (state : Machine) (frame : Invocation) : Bool :=
  !(state.frames.any fun other => other.live && other.invocation.parent == some frame.id)
def modify (state : Machine) (id : Nat) (change : Activation → Activation) : Machine :=
  {state with frames := state.frames.map fun frame => if frame.invocation.id = id then change frame else frame}

/-- Approved fixed-code contracts: these bodies use a shared scratch slot and
later consume it without per-invocation isolation. The local body does not. -/
def nonReentrant : Function → Bool
  | .sensitive | .replacement => true
  | .driver | .callback | .bridge | .localCode => false
def busyState (state : Machine) (resource : Resource) (except : Option Nat) : Bool :=
  state.frames.any fun frame =>
    frame.live && nonReentrant frame.invocation.function && frame.invocation.resource == resource &&
      except != some frame.invocation.id

theorem active_sensitive_is_busy (state : Machine) (frame : Invocation) (resource : Resource) (except : Option Nat)
    (live : active state frame) (sensitive : nonReentrant frame.function = true)
    (same : frame.resource = resource) (included : except ≠ some frame.id) :
    busyState state resource except = true := by
  obtain ⟨activation,found,identity⟩ := Option.map_eq_some'.mp live
  have frameIdentity : activation.invocation = frame := congrArg Prod.fst identity
  have stillLive : activation.live = true := congrArg Prod.snd identity
  have member : activation ∈ state.frames := List.mem_of_find?_eq_some found
  apply List.any_eq_true.mpr
  exact ⟨activation,member,by simp [frameIdentity,stillLive,sensitive,same,included]⟩

inductive Instruction where
  | snapshot | commit | restore | localAdd | ret
  | invoke (function : Option Function) (resource : Option Resource)
  deriving DecidableEq

/-- This is the function implementation, not a classification table. A nested
replacement performs its first write at entry and uses shared scratch later. -/
def instruction (program : Program) (frame : Invocation) : Nat → Option Instruction
  | pc => match frame.function, pc with
    | .driver, 0 => some (.invoke (some .sensitive) (some frame.resource))
    | .driver, 1 => some .ret
    | .sensitive, 0 => some .snapshot
    | .sensitive, 1 => some (.invoke (some .callback) (some frame.resource))
    | .sensitive, 2 => some .commit
    | .sensitive, 3 => some .ret
    | .replacement, 0 => some (if program.restoreAfter then .restore else .commit)
    | .replacement, 1 => some .ret
    | .callback, 0 => some (match program.route with
        | .direct => .invoke (some .replacement) (some frame.resource)
        | .deep => .invoke (some .bridge) (some frame.resource)
        | .sameFunction => if frame.depth < 3 then .invoke (some .sensitive) (some frame.resource) else .ret
        | .localOnly => .invoke (some .localCode) (some frame.resource)
        | .noCall => .ret
        | .unknownFunction => .invoke none (some frame.resource)
        | .unknownResource => .invoke (some .replacement) none)
    | .callback, 1 => some .ret
    | .bridge, 0 => some (.invoke (some .replacement) (some frame.resource))
    | .bridge, 1 => some .ret
    | .localCode, 0 => some .localAdd
    | .localCode, 1 => some .ret
    | _, _ => none

def record (before after : Machine) (event : Event) (status : Status) : Machine :=
  {after with
    clock := before.clock + 1
    trace := before.trace ++ [(before.clock,event,status)]
    failure := match status with | .advanced => none | .error reason => some reason}

def activeStep (program : Program) (state : Machine) (event : Event) : Machine :=
  let reject (reason : Failure) := record state state event (.error reason)
  let success (after : Machine) := record state after event .advanced
  match event with
  | .unsupported _ => reject .unsupportedPrimitive
  | .tick none => reject .unknownFrame
  | .tick (some id) => match lookup state id with
    | none => reject .unknownFrame
    | some activation =>
      let frame := activation.invocation
      if activation.live = false then reject .inactiveFrame
      else if current state frame = false then reject .wrongFrame
      else match instruction program frame activation.pc with
      | none => reject .pastEnd
      | some .ret => success (modify state id fun old => {old with live := false, pc := old.pc + 1})
      | some .localAdd => success (modify state id fun old => {old with localValue := old.localValue + 1, pc := old.pc + 1})
      | some .snapshot | some .commit | some .restore =>
        if program.guarded && busyState state frame.resource (some id) then reject .protectedState
        else
          let after := modify state id fun old => {old with pc := old.pc + 1}
          match instruction program frame activation.pc with
          | some .snapshot => success {after with scratch := state.scratch.write frame.resource (state.cells.read frame.resource)}
          | some .commit => success {after with cells := state.cells.write frame.resource (state.scratch.read frame.resource + 1)}
          | some .restore => success {after with cells := state.cells.write frame.resource (state.scratch.read frame.resource)}
          | _ => reject .unsupportedPrimitive
      | some (.invoke function resource) => match function, resource with
        | none, _ => reject .unknownFunction
        | some _, none => reject .unknownResource
        | some function, some resource =>
          if (lookup state state.nextId).isSome then reject .duplicateFrame
          else if program.guarded && nonReentrant function && busyState state resource none then reject .protectedState
          else
            let child : Invocation := ⟨state.nextId,some frame.id,frame.context,function,resource,frame.depth + 1⟩
            let parent := modify state id fun old => {old with pc := old.pc + 1}
            let entered := {parent with frames := parent.frames ++ [⟨child,0,0,true⟩], nextId := state.nextId + 1}
            let after := match function with
              | .replacement =>
                {entered with
                  cells := state.cells.write resource 7
                  scratch := state.scratch.write resource (state.cells.read resource)}
              | .driver | .sensitive | .callback | .bridge | .localCode => entered
            success after

def step (program : Program) (state : Machine) (event : Event) : Machine :=
  match state.failure with | some _ => state | none => activeStep program state event
abbrev Step (program : Program) := RaceExecution.Step (step program)
abbrev execute (program : Program) := RaceExecution.execute (step program)
abbrev perform (program : Program) := RaceExecution.perform (step program) Machine.failure
abbrev history (program : Program) := TransitionSystem.History.record (step program)

def root (id context : Nat) (resource : Resource) : Activation :=
  ⟨⟨id,none,context,.driver,resource,0⟩,0,0,true⟩
def initial (secondResource : Resource) (trace : List (Nat × Event × Status)) : Machine :=
  ⟨⟨0,0⟩,⟨0,0⟩,[root 0 0 .primary,root 1 1 secondResource],2,trace.length,trace,none⟩

theorem halted_step_preserves_exact_state (program state event reason) (halted : state.failure = some reason) :
    step program state event = state := by simp [step,halted]

theorem active_step_preserves_history (program state event) :
    ∃ suffix, (activeStep program state event).trace = state.trace ++ suffix := by
  cases event <;> simp only [activeStep]
  all_goals repeat' first | exact ⟨_,rfl⟩ | split

theorem step_preserves_history (program state event) :
    ∃ suffix, (step program state event).trace = state.trace ++ suffix := by
  cases failure : state.failure with
  | some reason => exact ⟨[],by simp [step,failure]⟩
  | none => simpa [step,failure] using active_step_preserves_history program state event

end CWE.ReentrantCallRuntime
