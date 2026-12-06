namespace SourceComparison

open CWE.ComparisonProtocol

def program : Program := ⟨.compareAll [.tenant, .identifier], .actual⟩

def run (request : Request) : Output request.occurrence :=
  CWE.ComparisonProtocol.run program request

def execute (input : RawInput) (history : List Audit) :
    Except Failure (Output input.occurrence) × List Audit :=
  let result : Except Failure (Output input.occurrence) := match input.left with
    | none => .error .missingLeft
    | some left => match input.right with
      | none => .error .missingRight
      | some right => .ok (run ⟨input.occurrence, left, right, input.securityRelevant⟩)
  match result with
  | .error _ => (result, history)
  | .ok _ => (result, history ++ [⟨input.occurrence, auditOutcome result⟩])

end SourceComparison
