namespace SourceErrorHandlingPolicy
open CWE.ErrorHandlingPolicyRuntime

def step (code : Code) : Operation := CWE.ErrorHandlingPolicyRuntime.evaluate code

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorHandlingPolicyRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => CWE.AuditedEvaluation.record (fun result => { summary result with trace := [] })
      request.occurrence (operation available request state) history

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.ErrorHandlingPolicyRuntime.capture credits history invocations

end SourceErrorHandlingPolicy
