namespace SourceQueryInformation
open CWE.QueryInformationRuntime

def safe : Operation := fun available request state =>
  let rewritten := available.map (fun environment => { environment with world := environment.world.map (fun entry => (entry.1,{ entry.2 with public := true })) })
  CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe rewritten request state

def raw : Operation := CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.QueryInformationRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.QueryInformationRuntime.execute operation available request state history

end SourceQueryInformation
