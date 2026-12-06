import Vulnology.CWE.BusTransactionsInput

/-! One deterministic approved continuation, used both to establish a bound
and to execute the actual manager protocol. Security-check operations do not
change manager progress; a denied transfer still drains the bus protocol.
Completion/release timestamps survive errors and idle cycles after release. -/
namespace CWE.BusManagerRuntime

open BusTransactionsInput

structure Progress where
  now : Nat
  data : Option Nat
  finished : Bool
  releasedAt : Option Nat
  failure : Option Failure
  deriving DecidableEq

def initial (now : Nat) (data : Option Nat) : Progress := ⟨now, data, false, none, none⟩

def advance (operation : ManagerOp) (progress : Progress) : Progress :=
  match progress.failure with
  | some _ => progress
  | none => match operation with
    | .tick cycles => { progress with now := progress.now + cycles }
    | .supply data =>
      if progress.finished then { progress with failure := some .dataAfterCompletion }
      else if progress.data.isSome then { progress with failure := some .duplicateData }
      else { progress with data := some data }
    | .finish =>
      if progress.finished then { progress with failure := some .repeatedCompletion }
      else if progress.data.isNone then { progress with failure := some .completionWithoutData }
      else { progress with finished := true }
    | .release =>
      if progress.releasedAt.isSome then { progress with failure := some .repeatedRelease }
      else if !progress.finished then { progress with failure := some .releaseBeforeCompletion }
      else { progress with releasedAt := some progress.now }
    | .stall => { progress with failure := some .managerStalled }

def step : Operation → Progress → Progress
  | .manager operation, progress => advance operation progress
  | .check _, progress => progress

def run : List Operation → Progress → Progress
  | [], progress => progress
  | operation :: rest, progress => run rest (step operation progress)

def timely (deadline : Nat) (releasedAt : Option Nat) : Bool :=
  match releasedAt with
  | none => false
  | some cycle => decide (cycle ≤ deadline)

def forecast (known : Known) (now : Nat) : Progress :=
  run known.continuation (initial now known.data)

end CWE.BusManagerRuntime
