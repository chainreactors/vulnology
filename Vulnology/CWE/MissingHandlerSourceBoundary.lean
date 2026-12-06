import Vulnology.CWE.MissingHandlerInterpretation
import Vulnology.Mod.ErrorHandlingPolicyRuntime

/-! Complete fixed-program source boundary. Execution is delegated to the
original replay, including its full raw invocations, frames and audit history.
There is no replacement evaluator, handler loop or request iterator. -/
namespace CWE.MissingHandlerSourceBoundary
open ErrorHandlingPolicyRuntime MissingHandlerInterpretation

private instance exceptDecidableEq [DecidableEq E] [DecidableEq A] : DecidableEq (Except E A)
  | .error left, .error right => if h : left = right then isTrue (by cases h; rfl) else isFalse (by intro same; cases same; exact h rfl)
  | .ok left, .ok right => if h : left = right then isTrue (by cases h; rfl) else isFalse (by intro same; cases same; exact h rfl)
  | .error _, .ok _ => isFalse (by intro same; cases same)
  | .ok _, .error _ => isFalse (by intro same; cases same)

structure Program where
  code : Code
  catches : CatchTable
  deriving DecidableEq
structure Caller where
  available : Option Environment
  requests : List Request
  initial : Snapshot
  lookup : PolicyCase
  occurrence : Nat
  caller : Nat
  thrown : Option ExceptionExamples.Error
  outerCatches : CatchTable
  deriving DecidableEq
structure Result where
  resolution : Except Failure Body
  replayed : Snapshot × List Frame
  dispatched : Option (Option (Option ExceptionExamples.Response))
  deriving DecidableEq
structure Capture where
  program : Program
  caller : Caller
  result : Result
  deriving DecidableEq

def exceptionCall (program : Program) (caller : Caller) : ExceptionCall :=
  ⟨caller.occurrence, caller.caller, caller.thrown, program.catches ++ caller.outerCatches⟩

def invocations (program : Program) (caller : Caller) : List Invocation :=
  caller.requests.map fun request => ⟨program.code, caller.available, request⟩

def run (program : Program) (caller : Caller) : Result :=
  ⟨resolve program.code caller.lookup.1 caller.lookup.2,
   replay (invocations program caller) caller.initial,
   caller.thrown.map (ExceptionExamples.dispatch (program.catches ++ caller.outerCatches))⟩

def capture (program : Program) (caller : Caller) : Capture :=
  ⟨program, caller, run program caller⟩

abbrev Conforms (program : Program) (caller : Caller) (result : Capture) : Prop :=
  result = capture program caller

theorem capture_preserves_raw_caller (program : Program) (caller : Caller) :
    (capture program caller).caller = caller := rfl

theorem initially_failed_replay_preserves_error_and_history
    (program : Program) (caller : Caller) (reason : Failure)
    (failed : caller.initial.state.failure = some reason) (request : Request) :
    execute (evaluate program.code) caller.available request caller.initial.state caller.initial.history =
      (caller.initial.state, caller.initial.history) :=
  execute_failed _ _ _ _ _ _ failed

end CWE.MissingHandlerSourceBoundary
