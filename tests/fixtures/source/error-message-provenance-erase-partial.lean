namespace SourceErrorMessageProvenance
open CWE.ErrorMessageProvenanceRuntime

def safe : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate (CWE.ErrorMessageProvenanceRuntime.safe)

def verbose : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with localScrub := false })

def propagated : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .propagate })

def wrapped : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .wrap,wrapperScrub := false })

def cleanWrapper : Operation := CWE.ErrorMessageProvenanceRuntime.evaluate ({ CWE.ErrorMessageProvenanceRuntime.safe with handler := .wrap,wrapperScrub := true })

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  { CWE.ErrorMessageProvenanceRuntime.run operation available requests state with outputs := [],pending := [],failure := none,trace := [] }

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorMessageProvenanceRuntime.execute operation available request state history

end SourceErrorMessageProvenance
