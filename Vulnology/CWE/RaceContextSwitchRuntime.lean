import Vulnology.CWE.RaceCWE368
import Vulnology.CWE.RaceExecution

/-! A bounded security-context switch language. Non-atomic begin changes the
presented context before its authority; finish aligns them. In exposed code,
an attacker request can stage behavior for the presented context using the old
authority. Staging is a real state effect but does not complete an operation.
Bound code stages behavior using the requested context's own authority. -/
namespace CWE.ContextSwitchRuntime

inductive Context where | trusted | untrusted | peer deriving DecidableEq
inductive SecurityClass where | elevated | ordinary deriving DecidableEq
def securityClass : Context → SecurityClass
  | .trusted => .elevated | .untrusted | .peer => .ordinary
inductive Mode where | exposed | bound | atomic | inaccessible deriving DecidableEq
structure Switch where
  occurrence : Nat
  source : Context
  target : Context
  deriving DecidableEq
structure Proposal where
  occurrence : Nat
  context : Context
  authority : Context
  deriving DecidableEq
inductive Event where
  | beginSwitch (occurrence : Nat) (target : Context)
  | finishSwitch (occurrence : Nat)
  | request (occurrence : Nat) (context : Context)
  | unsupported (opcode : Nat)
  deriving DecidableEq
inductive Failure where
  | alreadySwitching | duplicateOccurrence | noSwitch | occurrenceMismatch | contextMismatch
  | inaccessible | unsupportedPrimitive
  deriving DecidableEq
inductive Status where | advanced | error (reason : Failure) deriving DecidableEq
structure Machine where
  presented : Context
  authority : Context
  pending : Option Switch
  begun : List Nat
  proposals : List Proposal
  clock : Nat
  trace : List (Nat × Event × Status)
  failure : Option Failure
  deriving DecidableEq

def initial (context : Context) : Machine := ⟨context, context, none, [], [], 0, [], none⟩
def record (before after : Machine) (event : Event) (status : Status) : Machine :=
  { after with
    clock := before.clock + 1
    trace := before.trace ++ [(before.clock, event, status)]
    failure := match status with | .advanced => none | .error reason => some reason }

def activeStep (mode : Mode) (state : Machine) (event : Event) : Machine :=
  let success (after : Machine) := record state after event .advanced
  let reject (reason : Failure) := record state state event (.error reason)
  match event with
  | .unsupported _ => reject .unsupportedPrimitive
  | .beginSwitch occurrence target =>
    if occurrence ∈ state.begun then reject .duplicateOccurrence
    else match state.pending with
    | some _ => reject .alreadySwitching
    | none =>
      if mode = .atomic then success { state with presented := target, authority := target, begun := state.begun ++ [occurrence] }
      else success { state with presented := target, pending := some ⟨occurrence, state.authority, target⟩, begun := state.begun ++ [occurrence] }
  | .finishSwitch occurrence =>
    match state.pending with
    | none => reject .noSwitch
    | some switching =>
      if switching.occurrence ≠ occurrence then reject .occurrenceMismatch
      else success { state with authority := switching.target, pending := none }
  | .request occurrence context =>
    match state.pending with
    | none => reject .noSwitch
    | some switching =>
      if switching.occurrence ≠ occurrence then reject .occurrenceMismatch
      else if state.presented ≠ context then reject .contextMismatch
      else if mode = .inaccessible then reject .inaccessible
      else success { state with proposals := state.proposals ++
        [⟨occurrence, context, if mode = .bound then context else state.authority⟩] }

def step (mode : Mode) (state : Machine) (event : Event) : Machine :=
  match state.failure with | some _ => state | none => activeStep mode state event
abbrev Step (mode : Mode) := RaceExecution.Step (step mode)
abbrev execute (mode : Mode) := RaceExecution.execute (step mode)
abbrev perform (mode : Mode) := RaceExecution.perform (step mode) Machine.failure

abbrev interpretation (mode : Mode) : SecurityContextSwitch Machine Event Nat Context where
  step := Step mode
  inScope := fun _ => True
  crossesBoundary := fun source target => securityClass source ≠ securityClass target
  beginSwitch := fun before event after occurrence source target =>
    before.failure = none ∧ before.pending = none ∧ occurrence ∉ before.begun ∧ before.authority = source ∧
    before.presented = source ∧ event = .beginSwitch occurrence target ∧
    after.failure = none ∧ after.pending = some ⟨occurrence, source, target⟩
  pending := fun state occurrence source target =>
    state.pending = some ⟨occurrence, source, target⟩ ∧
    state.presented = target ∧ state.authority = source
  attackerEffect := fun before event after occurrence source target =>
    event = .request occurrence target ∧ before.failure = none ∧ after.failure = none ∧
    before.pending = some ⟨occurrence, source, target⟩ ∧
    after.proposals = before.proposals ++ [⟨occurrence, target, source⟩] ∧
    securityClass source ≠ securityClass target

theorem halted_step_preserves_actual_state (mode state event reason) (halted : state.failure = some reason) :
    step mode state event = state := by simp [step, halted]

theorem active_step_preserves_history (mode state event) :
    ∃ suffix, (activeStep mode state event).trace = state.trace ++ suffix := by
  cases event <;> simp only [activeStep]
  all_goals repeat' first | exact ⟨_, rfl⟩ | split

theorem step_preserves_history (mode state event) :
    ∃ suffix, (step mode state event).trace = state.trace ++ suffix := by
  cases failure : state.failure with
  | some reason => exact ⟨[], by simp [step, failure]⟩
  | none => simpa [step, failure] using active_step_preserves_history mode state event

end CWE.ContextSwitchRuntime
