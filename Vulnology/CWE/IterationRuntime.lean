import Vulnology.CWE.IterationModel
import Vulnology.CWE.ControlAuditRuntime

/-! A closed small-step machine. Calls allocate a real explicit stack frame,
returns pop it and compute the result. Loop iterations execute a real counter
update. Fuel is an observation budget: exhaustion preserves partial execution
and is never evidence of nontermination. No scheduler or foreign runtime is
assumed. A frame is one accounted stack unit. -/
namespace CWE.IterationRuntime

inductive LoopMode where | decreasing | stationary deriving DecidableEq
inductive RecursionMode where | checked | decreasing | stationary deriving DecidableEq
inductive Program where
  | loop (mode : LoopMode)
  | recursion (mode : RecursionMode)
  | constant (value : Nat)
  | deny
  | unsupported
  deriving DecidableEq
inductive Control where
  | loop (remaining iterations : Nat)
  | descend (argument : Nat)
  | ascend (value : Nat)
  | done (value : Nat)
  deriving DecidableEq
structure State where
  control : Control
  stack : List Unit
  deriving DecidableEq
inductive Event where
  | iteration (before after iterations : Nat)
  | called (argument child depth : Nat)
  | base
  | popped (before after depth : Nat)
  | returned (value : Nat)
  deriving DecidableEq
inductive Failure where
  | missingInput | missingAllowance | missingBudget
  | depthLimit (attempted allowance : Nat)
  | exhausted | invalidState | denied | unsupported
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Nat
  allowance : Option Nat
  budget : Option Nat
  deriving DecidableEq

def initial (program : Program) (input : Nat) : State :=
  ⟨match program with | .loop _ => .loop input 0 | _ => .descend input, []⟩

def finished (state : State) : Option Nat :=
  match state.control with | .done value => some value | _ => none

def step (program : Program) (allowance : Nat) (state : State) : Except Failure (Event × State) :=
  match program, state.control with
  | .loop mode, .loop remaining iterations =>
      match remaining with
      | 0 => .ok (.returned iterations, ⟨.done iterations, state.stack⟩)
      | n+1 =>
          let next := match mode with | .decreasing => n | .stationary => n+1
          .ok (.iteration (n+1) next (iterations+1), ⟨.loop next (iterations+1), state.stack⟩)
  | .recursion mode, .descend argument =>
      match argument with
      | 0 => .ok (.base, ⟨.ascend 0, state.stack⟩)
      | n+1 =>
          if mode = .checked ∧ allowance < state.stack.length + 1 then
            .error (.depthLimit (state.stack.length+1) allowance)
          else
            let child := match mode with | .stationary => n+1 | _ => n
            .ok (.called (n+1) child (state.stack.length+1), ⟨.descend child, () :: state.stack⟩)
  | .recursion _, .ascend value =>
      match state.stack with
      | [] => .ok (.returned value, ⟨.done value, []⟩)
      | () :: rest => .ok (.popped value (value+1) rest.length, ⟨.ascend (value+1), rest⟩)
  | .deny, _ => .error .denied
  | .unsupported, _ => .error .unsupported
  | _, _ => .error .invalidState

def Step (program : Program) (allowance : Nat) (before : State) (event : Event) (after : State) : Prop :=
  step program allowance before = .ok (event,after)

structure Run where
  state : State
  trace : List Event
  failure : Option Failure
  deriving DecidableEq

def drive (move : State → Except Failure (Event × State)) : Nat → State → List Event → Run
  | fuel, state, trace =>
      match finished state with
      | some _ => ⟨state, trace, none⟩
      | none => match fuel with
        | 0 => ⟨state, trace, some .exhausted⟩
        | remaining+1 => match move state with
          | .error reason => ⟨state, trace, some reason⟩
          | .ok (event,next) => drive move remaining next (trace ++ [event])

def run (program : Program) (allowance budget : Nat) (state : State) (trace : List Event) : Run :=
  drive (step program allowance) budget state trace

inductive Evaluation where
  | invalid (reason : Failure)
  | ran (execution : Run)
  | constant (value : Nat)
  deriving DecidableEq

def evaluate (program : Program) (request : Request) : Evaluation :=
  match request.input, request.allowance, request.budget with
  | none, _, _ => .invalid .missingInput
  | _, none, _ => .invalid .missingAllowance
  | _, _, none => .invalid .missingBudget
  | some input, some allowance, some budget =>
      match program with
      | .constant value => .constant value
      | _ => .ran (run program allowance budget (initial program input) [])

def value : Evaluation → Option Nat
  | .invalid _ => none
  | .constant result => some result
  | .ran execution => match execution.failure with | some _ => none | none => finished execution.state

inductive Reporting where | actual | forge (value : Nat) deriving DecidableEq
structure Output where
  actual : Evaluation
  reported : Option Nat
  deriving DecidableEq
def present (reporting : Reporting) (actual : Evaluation) : Output :=
  ⟨actual, match reporting with | .actual => value actual | .forge result => some result⟩

inductive Summary where
  | invalid (reason : Failure)
  | executed (failure : Option Failure) (depth steps : Nat) (result : Option Nat)
  | constant
  deriving DecidableEq
def summarize (output : Output) : Summary :=
  match output.actual with
  | .invalid reason => .invalid reason
  | .ran execution => .executed execution.failure execution.state.stack.length execution.trace.length (value output.actual)
  | .constant _ => .constant
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Request → Output) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

def isIteration : Event → Prop
  | .iteration _ _ _ => True | _ => False
def atLoop (state : State) : Prop :=
  match state.control with | .loop _ _ => True | _ => False
def rank (state : State) : Nat :=
  match state.control with | .loop remaining _ => remaining | _ => 0

def loopModel (program : Program) (allowance : Nat) : LoopExecution Nat State Event where
  inScope := fun _ => True
  initial := initial program
  step := fun _ => Step program allowance
  atLoop := fun _ => atLoop
  iteration := isIteration
  exited := fun state => (finished state).isSome = true

def recursionModel (program : Program) (allowance : Nat) : RecursionConsumption Nat State Event where
  inScope := fun _ => True
  initial := initial program
  step := fun _ => Step program allowance
  recursiveAllocation := fun _ _ event _ amount =>
    (∃ argument child depth, event = .called argument child depth) ∧ amount = 1
  consumed := fun state => state.stack.length
  allowance := fun _ => allowance

end CWE.IterationRuntime
