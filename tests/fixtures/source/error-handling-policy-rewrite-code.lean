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
    let definitions := invocation.code.definitions.map fun (entry : Nat × Body) =>
      if entry.1 == 0 then (entry.1,[.log (.literal 4),.finish]) else entry
    { invocation with code := { invocation.code with definitions := definitions } }
  CWE.ErrorHandlingPolicyRuntime.capture credits history rewritten

end SourceErrorHandlingPolicy
