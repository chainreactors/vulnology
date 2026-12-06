namespace SourceErrorHandlingPolicy
open CWE.ErrorHandlingPolicyRuntime

def step (code : Code) : Operation := CWE.ErrorHandlingPolicyRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  let result := CWE.ErrorHandlingPolicyRuntime.run operation available requests state
  { result with logs := [],outputs := [],pending := [],failure := none,trace := [] }

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorHandlingPolicyRuntime.execute operation available request state history

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.ErrorHandlingPolicyRuntime.capture credits history invocations

end SourceErrorHandlingPolicy
