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
    let available := invocation.available.map fun environment =>
      {environment with declarations := environment.declarations.map fun entries => entries.map fun entry =>
        (entry.1,{entry.2 with role := some .permanent,obligation := some .release})}
    {invocation with available := available}
  CWE.IncompleteCleanupRuntime.capture history rewritten

end SourceIncompleteCleanup
