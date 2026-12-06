namespace SourceIncompleteCleanup
open CWE.IncompleteCleanupRuntime

def step (code : Code) : Operation := CWE.IncompleteCleanupRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.IncompleteCleanupRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => CWE.AuditedEvaluation.record (fun result => {summary result with trace := []})
      request.occurrence (operation available request state) history

def capture (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.IncompleteCleanupRuntime.capture history invocations

end SourceIncompleteCleanup
