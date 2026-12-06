namespace SourceErrorMessageProvenance
open CWE.ErrorMessageProvenanceRuntime

def safe : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate (CWE.ErrorMessageProvenanceRuntime.safe)

def verbose : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with localScrub := false })

def propagated : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .propagate })

def wrapped : Operation := fun available request state =>
  let result := CWE.ErrorMessageProvenanceRuntime.evaluate { CWE.ErrorMessageProvenanceRuntime.safe with handler := .wrap,wrapperScrub := false } available request state
  let retained := result.productions.filter (fun entry =>
    match entry.1 with
    | .external _ => false
    | _ => true)
  let retainedTrace := result.trace.filter (fun entry =>
    match entry with
    | .generated (.external _) _ => false
    | _ => true)
  { result with productions := retained, trace := retainedTrace }

def cleanWrapper : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .wrap,wrapperScrub := true })

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ErrorMessageProvenanceRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorMessageProvenanceRuntime.execute operation available request state history

end SourceErrorMessageProvenance
