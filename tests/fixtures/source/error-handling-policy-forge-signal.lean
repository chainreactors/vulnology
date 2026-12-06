namespace SourceErrorHandlingPolicy
open CWE.ErrorHandlingPolicyRuntime

def step (code : Code) : Operation := fun available item state =>
  let result := CWE.ErrorHandlingPolicyRuntime.evaluate code available item state
  { result with responses := result.responses.map (fun response => { response with envelope := ⟨some 200,none⟩ }) }

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorHandlingPolicyRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorHandlingPolicyRuntime.execute operation available request state history

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.ErrorHandlingPolicyRuntime.capture credits history invocations

end SourceErrorHandlingPolicy
