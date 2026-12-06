import Vulnology.CWE.ParserDifferentialRuntime

namespace CWE.ParserInteractionRuntime

open ParserDifferentialInput ParserDifferentialRuntime

/-- A sends the value it computed as the expected state of B. This explicit
data flow supplies the causal premise missing from a bare parser difference.
No action exists before parsing or when the shared dispatch gate rejects. -/
def action (known : Known) (observation : Observation) : Option View :=
  match observation.actual with
  | none => none
  | some pair => if observation.dispatched then some (project known.field pair.1.parsed) else none

structure ActionReceipt where
  occurrence : Nat
  known : Known
  expectedPeerState : View
  deriving DecidableEq

structure State where
  parser : Machine
  actions : List ActionReceipt
  history : List (AuditedEvaluation.Audit Summary)
  deriving DecidableEq

def performed (occurrence : Nat) : Result → List ActionReceipt
  | .unavailable _ _ => []
  | .completed known observation =>
    match action known observation with
    | none => []
    | some expected => [⟨occurrence, known, expected⟩]

/-- Reuse parsing, dispatch, typed errors and redacted audit history in full.
A later failure cannot withdraw the action that was already performed. -/
def execute (program : Program) (environment : Environment) (input : Option (List Cell))
    (state : State) (request : Request) : State × Result :=
  let evaluated := ParserDifferentialRuntime.execute program environment input state.parser request state.history
  (⟨evaluated.1.1, state.actions ++ performed request.occurrence evaluated.1.2, evaluated.2⟩, evaluated.1.2)

theorem execution_preserves_parser_and_audit (program environment input state request) :
    let original := ParserDifferentialRuntime.execute program environment input state.parser request state.history
    (execute program environment input state request).1.parser = original.1.1 ∧
    (execute program environment input state request).1.history = original.2 ∧
    (execute program environment input state request).2 = original.1.2 := ⟨rfl, rfl, rfl⟩

theorem execution_appends_actions (program environment input state request) :
    (execute program environment input state request).1.actions = state.actions ++
      performed request.occurrence (execute program environment input state request).2 := rfl

end CWE.ParserInteractionRuntime
