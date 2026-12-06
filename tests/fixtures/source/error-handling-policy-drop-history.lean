namespace SourceErrorHandlingPolicy
open CWE.ErrorHandlingPolicyRuntime

def step (code : Code) : Operation := CWE.ErrorHandlingPolicyRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorHandlingPolicyRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (_ : List Audit) : Machine × List Audit :=
  (operation available request state,[])

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.ErrorHandlingPolicyRuntime.capture credits history invocations

end SourceErrorHandlingPolicy
