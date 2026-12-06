import Vulnology.CWE.DataPropagationInput
import Vulnology.CWE.ControlAuditRuntime

/-! Recipient execution consumes the actual payload, records the call or
state transition, and accumulates its received values. A receiver failure is
after entry and cannot erase the handoff or its effects. Reports are separate
from the actual receipt. Pre-transfer rejection preserves all prior state. -/
namespace CWE.DataPropagationRuntime

open DataPropagationInput

inductive TransferKind where
  | control | transition
  deriving DecidableEq

structure Receipt where
  kind : TransferKind
  receiver : Key
  payload : List Cell
  deriving DecidableEq

structure Machine where
  phase : Nat
  calls : List (Key × List Cell)
  transitions : List (Nat × Nat × List Cell)
  receivedSum : Nat
  deriving DecidableEq

structure Observation where
  actual : Option Receipt
  reported : List Cell
  failure : Option Failure
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (known : Known) (observation : Observation)
  deriving DecidableEq

inductive Program where
  | checked | forward | reportOnly | abortBefore | abortAfter
  | omit (field : Nat)
  | corrupt (field value : Nat)
  deriving DecidableEq

def stopped (machine : Machine) (known : Known) (failure : Failure) : Machine × Result :=
  (machine, .completed known ⟨none, [], some failure⟩)

def receive (machine : Machine) (known : Known) (payload reported : List Cell) (failAfter : Bool) : Machine × Result :=
  let failure := if failAfter then some Failure.receiverFailed else none
  let total := machine.receivedSum + (payload.map Prod.snd).sum
  match known.key.2.1 with
  | .component _ | .function _ =>
    ({ machine with calls := machine.calls ++ [(known.key, payload)], receivedSum := total },
      .completed known ⟨some ⟨.control, known.key, payload⟩, reported, failure⟩)
  | .state phase =>
    ({ machine with
      phase := phase
      transitions := machine.transitions ++ [(machine.phase, phase, payload)]
      receivedSum := total },
      .completed known ⟨some ⟨.transition, known.key, payload⟩, reported, failure⟩)

def evaluate (program : Program) (environment : Environment) (source : Option (List Cell))
    (machine : Machine) (request : Request) : Machine × Result :=
  match admit environment source request with
  | .error failure => (machine, .unavailable failure request)
  | .ok known =>
    match program with
    | .checked =>
      if known.Complete known.source then receive machine known known.source known.source false
      else stopped machine known (.incompleteSource (known.missingFields known.source))
    | .forward => receive machine known known.source known.source false
    | .reportOnly => receive machine known known.source (known.requirements.map Item.cell) false
    | .abortBefore => stopped machine known .abortedBeforeTransfer
    | .abortAfter => receive machine known known.source known.source true
    | .omit field =>
      let payload := known.source.filter fun cell => cell.1 != field
      receive machine known payload payload false
    | .corrupt field value =>
      let payload := known.source.map fun cell => if cell.1 = field then (field, value) else cell
      receive machine known payload payload false

inductive Summary where
  | unavailable (failure : Failure)
  | completed (transfer : Option TransferKind) (failure : Option Failure)
  deriving DecidableEq

def summarize : Machine × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ observation) => .completed (observation.actual.map Receipt.kind) observation.failure

def execute (program : Program) (environment : Environment) (source : Option (List Cell))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment source machine request) history

theorem audit_preserves_history (program environment source machine request history) :
    (execute program environment source machine request history).2 =
      history ++ [⟨request.occurrence, summarize (evaluate program environment source machine request)⟩] := rfl

end CWE.DataPropagationRuntime
