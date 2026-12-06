namespace SourceSecurityInformation
open CWE.SecurityInformationRuntime

def safe : Operation := fun available request state =>
  let rewritten := available.map (fun environment => ⟨environment.sources.map (fun entry =>
    (entry.1,{ entry.2 with nature := .document, relevant := false }))⟩)
  CWE.SecurityInformationRuntime.evaluate .preserve rewritten request state

def head : Operation := CWE.SecurityInformationRuntime.evaluate .head

def semantic : Operation := CWE.SecurityInformationRuntime.evaluate .withoutOrigin

def corrupt : Operation := CWE.SecurityInformationRuntime.evaluate .corrupt

def discard : Operation := CWE.SecurityInformationRuntime.evaluate .discard

def padding : Operation := CWE.SecurityInformationRuntime.evaluate .withoutPadding

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.SecurityInformationRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.SecurityInformationRuntime.execute operation available request state history

end SourceSecurityInformation
