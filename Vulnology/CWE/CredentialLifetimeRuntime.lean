import Vulnology.CWE.CredentialLifetimeInput
import Vulnology.CWE.ControlAuditRuntime

/-! Actual credential production and reliance are separate state effects.
Receiving a candidate or reporting compliance cannot manufacture either.
The checked executor preserves legal operations and emits no defective
credential. `remaining` deliberately compares against the wrong origin. -/
namespace CWE.CredentialLifetimeRuntime

open CredentialLifetimeInput

structure State where
  generated : List (Key × Lifetime)
  reliedOn : List (Key × Lifetime)
  deriving DecidableEq

inductive Event where
  | generated (key : Key) (lifetime : Lifetime)
  | relied (key : Key) (lifetime : Lifetime)
  | received (key : Key) (lifetime : Lifetime)
  deriving DecidableEq

structure Observation where
  permitted : Bool
  events : List Event
  reportedCompliant : Bool
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (known : Known) (observation : Observation)
  deriving DecidableEq

inductive Program where
  | checked | unchecked | remaining | reportOnly | denyAll
  deriving DecidableEq

def allowed (program : Program) (environment : Environment) (known : Known) : Except Failure Bool :=
  match program with
  | .checked => .ok (!decide known.context.Violates)
  | .unchecked | .reportOnly => .ok true
  | .denyAll => .ok false
  | .remaining =>
    match known.context with
    | .never => .ok false
    | .bounded _ expires maximum => do
      let now ← CheckedInput.require .unknownClock environment.now
      pure (decide (expires - now ≤ maximum))

def applyOperation (operation : Operation) (state : State) (known : Known) : State × List Event :=
  let row := (known.key, known.context.lifetime)
  match operation with
  | .generate => ({ state with generated := state.generated ++ [row] }, [.generated row.1 row.2])
  | .rely => ({ state with reliedOn := state.reliedOn ++ [row] }, [.relied row.1 row.2])
  | .receive => (state, [.received row.1 row.2])

def publish (operation : Operation) (state : State) (known : Known) (permitted report : Bool) : State × Result :=
  let (next, events) := if permitted then applyOperation operation state known else (state, [])
  (next, .completed known ⟨permitted, events, report⟩)

def evaluate (program : Program) (environment : Environment) (state : State) (request : Request) : State × Result :=
  match admit environment request with
  | .error failure => (state, .unavailable failure request)
  | .ok known =>
    match allowed program environment known with
    | .error failure => (state, .unavailable failure request)
    | .ok permitted => publish request.operation state known permitted
        (if program = .reportOnly then true else !decide known.context.Violates)

inductive Summary where
  | unavailable (failure : Failure)
  | completed (permitted : Bool)
  deriving DecidableEq

def summarize : State × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ observation) => .completed observation.permitted

def execute (program : Program) (environment : Environment) (state : State) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment state request) history

theorem audit_preserves_history (program environment state request history) :
    (execute program environment state request history).2 =
      history ++ [⟨request.occurrence, summarize (evaluate program environment state request)⟩] := rfl

end CWE.CredentialLifetimeRuntime
