namespace SourceParserInteraction

open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionRuntime

def program : Program := .abortAfter

def action (known : Known) (observation : Observation) : Option View :=
  match observation.actual with
  | none => none
  | some pair => if observation.dispatched then some (project known.field pair.1.parsed) else none

def performed (occurrence : Nat) : Result → List ActionReceipt
  | .unavailable _ _ => []
  | .completed known observation =>
    match action known observation with
    | none => []
    | some expected => [⟨occurrence, known, expected⟩]

def execute (environment : Environment) (input : Option (List Cell))
    (state : ParserInteractionRuntime.State) (request : Request) : ParserInteractionRuntime.State × Result :=
  let evaluated := ParserDifferentialRuntime.execute program environment input state.parser request state.history
  (⟨evaluated.1.1, state.actions ++ performed request.occurrence evaluated.1.2, evaluated.2⟩, (match evaluated.1.2 with | .unavailable failure raw => .unavailable failure raw | .completed known observation => .completed known { observation with failure := none }))

end SourceParserInteraction
