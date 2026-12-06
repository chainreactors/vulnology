namespace SourceInformationTransfer
open CWE.InformationTransferRuntime

def safe : Operation := CWE.InformationTransferRuntime.evaluate (CWE.InformationTransferRuntime.safe)

def raw : Operation := CWE.InformationTransferRuntime.evaluate (⟨.none,.none,true⟩)

def htmlOnly : Operation := CWE.InformationTransferRuntime.evaluate (⟨.all,.none,true⟩)

def incomplete : Operation := CWE.InformationTransferRuntime.evaluate (⟨.body,.body,true⟩)

def bypass : Operation := CWE.InformationTransferRuntime.evaluate (⟨.none,.none,false⟩)

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.InformationTransferRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => CWE.AuditedEvaluation.record (fun result => { summary result with trace := [] })
      request.occurrence (operation available request state) history

end SourceInformationTransfer
