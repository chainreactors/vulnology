namespace SourceErrorHandlingPolicy
open CWE.ErrorHandlingPolicyRuntime

def step (code : Code) : Operation := fun available item state =>
  let rewritten := available.map (fun environment => match environment.statusMeaning with
    | some _ => environment
    | none => { environment with statusMeaning := some [(200,false),(404,true),(500,true)] })
  CWE.ErrorHandlingPolicyRuntime.evaluate code rewritten item state

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorHandlingPolicyRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorHandlingPolicyRuntime.execute operation available request state history

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.ErrorHandlingPolicyRuntime.capture credits history invocations

end SourceErrorHandlingPolicy
