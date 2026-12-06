namespace SourceIncompleteCleanup
open CWE.IncompleteCleanupRuntime

def step (code : Code) : Operation := CWE.IncompleteCleanupRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  let result := CWE.IncompleteCleanupRuntime.run operation available requests state
  let heap := {result.resource.heap with resources := result.resource.heap.resources.map (fun resource =>
    {resource with words := List.replicate resource.words.length 0})}
  {result with resource := {result.resource with heap := heap},pending := [],failure := none,trace := []}

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.IncompleteCleanupRuntime.execute operation available request state history

def capture (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.IncompleteCleanupRuntime.capture history invocations

end SourceIncompleteCleanup
