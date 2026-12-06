namespace SourceQueryInformation
open CWE.QueryInformationRuntime

def safe : Operation := CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe

def raw : Operation := CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.QueryInformationRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => CWE.AuditedEvaluation.record (fun result => { summary result with trace := [] })
      request.occurrence (operation available request state) history

end SourceQueryInformation
