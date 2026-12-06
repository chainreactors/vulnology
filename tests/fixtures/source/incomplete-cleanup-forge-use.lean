namespace SourceIncompleteCleanup
open CWE.IncompleteCleanupRuntime

def step (code : Code) : Operation := fun available item state =>
  let result := CWE.IncompleteCleanupRuntime.evaluate code available item state
  match item.input, result.births.getLast? with
  | some (.acquire _ _ _ _ _),some origin => {result with trace := result.trace ++ [.used origin.pointer 0 0]}
  | _,_ => result

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.IncompleteCleanupRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.IncompleteCleanupRuntime.execute operation available request state history

def capture (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.IncompleteCleanupRuntime.capture history invocations

end SourceIncompleteCleanup
