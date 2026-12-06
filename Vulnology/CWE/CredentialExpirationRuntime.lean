import Vulnology.CWE.CredentialExpirationInput
import Vulnology.CWE.ControlAuditRuntime

/-! The execution trace records actual calls to the expiration inspector.
Reported checks and final admission decisions are separate outputs. Raw
metadata comes from the host-approved registry, never from request trust bits.
All failures are explicit; raw request identity and prior audit rows survive. -/
namespace CWE.CredentialExpirationRuntime

open CredentialExpirationInput

structure Assessment where
  key : Key
  context : ExpirationContext
  expired : Bool
  deriving DecidableEq

def inspect (known : Known) : Assessment :=
  ⟨known.key, known.context, decide known.context.Expired⟩

structure Observation where
  assessments : List Assessment
  reportedExpired : Option Bool
  decision : Except Failure Bool

structure Counter where
  protectedValue : Nat
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (known : Known) (observation : Observation)

def publish (counter : Counter) (known : Known) (observation : Observation) : Counter × Result :=
  let next := match observation.decision with
    | .ok true => ⟨counter.protectedValue + 1⟩
    | .ok false | .error _ => counter
  (next, .completed known observation)

def inspected (known : Known) (ignoreResult : Bool) : Observation :=
  let assessment := inspect known
  ⟨[assessment], some assessment.expired, .ok (ignoreResult || !assessment.expired)⟩

inductive Program where
  | checked | skip | reportOnly | ignoreResult | denyAll
  | otherCredential (credential : Nat × Nat)
  | frozenClock (now : Nat)
  deriving DecidableEq

def evaluate (program : Program) (environment : Environment) (counter : Counter) (request : Request) :
    Counter × Result :=
  match admit environment request with
  | .error failure => (counter, .unavailable failure request)
  | .ok known =>
    let observation := match program with
      | .checked => inspected known false
      | .ignoreResult => inspected known true
      | .skip => ⟨[], none, .ok true⟩
      | .reportOnly => ⟨[], some false, .ok true⟩
      | .denyAll => ⟨[], none, .ok false⟩
      | .frozenClock now => inspected { known with context := known.context.withClock now } false
      | .otherCredential credential =>
        match admit environment { request with credential := some credential } with
        | .ok other => inspected other false
        | .error failure => ⟨[], none, .error failure⟩
    publish counter known observation

inductive Summary where
  | unavailable (failure : Failure)
  | completed (decision : Except Failure Bool)

def summarize : Counter × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ observation) => .completed observation.decision

def execute (program : Program) (environment : Environment) (counter : Counter) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment counter request) history

theorem audit_preserves_history (program environment counter request history) :
    (execute program environment counter request history).2 =
      history ++ [⟨request.occurrence, summarize (evaluate program environment counter request)⟩] := rfl

end CWE.CredentialExpirationRuntime
