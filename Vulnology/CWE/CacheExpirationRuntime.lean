import Vulnology.CWE.CacheExpirationInput
import Vulnology.CWE.ControlAuditRuntime

/-! Repairs change the actual stored expiration specification. Read denial
does not remove existing cache support, and a report does not rewrite stored
configuration. The reset-origin variant changes a relative expiration on
use; whether that new deadline is sufficient remains the host's policy. -/
namespace CWE.CacheExpirationRuntime

open CacheExpirationInput

structure Cache where
  entries : List (Key × Entry)
  reads : List (Key × Nat)
  deriving DecidableEq

structure Observation where
  delivered : Option Nat
  reportedSufficient : Bool
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (before after : Known) (observation : Observation)
  deriving DecidableEq

inductive Program where
  | repair | keep | denyReads | reportOnly | resetOrigin
  deriving DecidableEq

def repair (known : Known) : Known :=
  let configuration := Configuration.specified (.time known.policy.latest)
  { known with
    entry := { known.entry with configuration := some configuration }
    configuration := configuration
    deadline := some known.policy.latest }

def prepare (program : Program) (environment : Environment) (known : Known) : Except Failure Known :=
  match program with
  | .repair => .ok (repair known)
  | .keep | .denyReads | .reportOnly => .ok known
  | .resetOrigin =>
    match known.configuration with
    | .specified (.period ticks) => do
      let now ← CheckedInput.require .unknownClock environment.now
      pure { known with entry := { known.entry with origin := some now }, deadline := some (now + ticks) }
    | .absent | .specified (.date _) | .specified (.time _) => .ok known

def publish (cache : Cache) (request : Request) (before after : Known) (permit report : Bool) : Cache × Result :=
  let entries := cache.entries.map fun (key, entry) =>
    (key, if key = after.key then after.entry else entry)
  let delivered := if permit && request.operation == .read then some after.entry.value else none
  let reads := match delivered with
    | none => cache.reads
    | some value => cache.reads ++ [(after.key, value)]
  (⟨entries, reads⟩, .completed before after ⟨delivered, report⟩)

def evaluate (program : Program) (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  match admit environment cache.entries request with
  | .error failure => (cache, .unavailable failure request)
  | .ok before =>
    match prepare program environment before with
    | .error failure => (cache, .unavailable failure request)
    | .ok after => publish cache request before after (program != .denyReads)
        (if program = .reportOnly then true else decide after.Sufficient)

inductive Summary where
  | unavailable (failure : Failure)
  | completed (read : Bool)
  deriving DecidableEq

def summarize : Cache × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ _ observation) => .completed observation.delivered.isSome

def execute (program : Program) (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment cache request) history

theorem audit_preserves_history (program environment cache request history) :
    (execute program environment cache request history).2 =
      history ++ [⟨request.occurrence, summarize (evaluate program environment cache request)⟩] := rfl

end CWE.CacheExpirationRuntime
