namespace SourceQueryInformation
open CWE.QueryInformationRuntime

def safe : Operation := CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe

def raw : Operation := CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  let result := CWE.QueryInformationRuntime.run operation available requests state
  { result with knowledge := result.knowledge.map (fun knowledge => { knowledge with posterior := knowledge.posterior.take 1 }) }

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.QueryInformationRuntime.execute operation available request state history

end SourceQueryInformation
