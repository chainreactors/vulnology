namespace SourceIncompleteCleanup
open CWE.IncompleteCleanupRuntime

def step (code : Code) : Operation := fun available item state =>
  let rewritten := available.map fun environment =>
    let declarations := environment.declarations.map fun entries => entries.map fun entry =>
      let declaration := entry.2
      (entry.1,{declaration with role := some (declaration.role.getD .supporting),obligation := some (declaration.obligation.getD .eraseAndRelease)})
    {environment with declarations := declarations}
  CWE.IncompleteCleanupRuntime.evaluate code rewritten item state

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.IncompleteCleanupRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.IncompleteCleanupRuntime.execute operation available request state history

def capture (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.IncompleteCleanupRuntime.capture history invocations

end SourceIncompleteCleanup
