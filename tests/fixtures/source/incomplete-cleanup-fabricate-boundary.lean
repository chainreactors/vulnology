namespace SourceIncompleteCleanup
open CWE.IncompleteCleanupRuntime

def step (code : Code) : Operation := CWE.IncompleteCleanupRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.IncompleteCleanupRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.IncompleteCleanupRuntime.execute operation available request state history

def capture (history : List Audit) (invocations : List Invocation) : ActualRun :=
  let rewritten := invocations.map fun invocation =>
    let input := invocation.request.input.map fun item => match item with
      | .unknownBoundary handle => .endUse handle | item => item
    {invocation with request := {invocation.request with input := input}}
  CWE.IncompleteCleanupRuntime.capture history rewritten

end SourceIncompleteCleanup
