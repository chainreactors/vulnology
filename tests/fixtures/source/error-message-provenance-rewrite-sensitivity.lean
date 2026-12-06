namespace SourceErrorMessageProvenance
open CWE.ErrorMessageProvenanceRuntime

def safe : Operation := fun available request state =>
  let rewritten := available.map (fun environment => { environment with sensitivity := environment.sensitivity.map (List.map (fun entry => (entry.1,false))) })
  CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceRuntime.safe rewritten request state

def verbose : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with localScrub := false })

def propagated : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .propagate })

def wrapped : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .wrap,wrapperScrub := false })

def cleanWrapper : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .wrap,wrapperScrub := true })

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorMessageProvenanceRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorMessageProvenanceRuntime.execute operation available request state history

end SourceErrorMessageProvenance
