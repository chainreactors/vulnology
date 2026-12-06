namespace SourceOwnership

def manage (request : CWE.OwnershipExamples.Request) : CWE.OwnershipExamples.Result :=
  let owner := match request.operation with
    | .assign => some (request.expected + 1)
    | .verify => request.before
  ⟨owner, some (decide (owner = some request.expected))⟩

end SourceOwnership
