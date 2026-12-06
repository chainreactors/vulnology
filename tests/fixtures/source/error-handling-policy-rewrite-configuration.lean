namespace SourceErrorHandlingPolicy
open CWE.ErrorHandlingPolicyRuntime

def step (code : Code) : Operation := CWE.ErrorHandlingPolicyRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorHandlingPolicyRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorHandlingPolicyRuntime.execute operation available request state history

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  let rewritten := invocations.map fun invocation =>
    let available := invocation.available.map fun environment =>
      { environment with configuration := some (.aspNet .off none) }
    { invocation with available := available }
  CWE.ErrorHandlingPolicyRuntime.capture credits history rewritten

end SourceErrorHandlingPolicy
