namespace SourceInformationTransfer
open CWE.InformationTransferRuntime

def safe : Operation := fun available request state =>
  CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
    (some (available.getD ⟨[],[],none,none,none,none⟩)) request state

def raw : Operation := CWE.InformationTransferRuntime.evaluate (⟨.none,.none,true⟩)

def htmlOnly : Operation := CWE.InformationTransferRuntime.evaluate (⟨.all,.none,true⟩)

def incomplete : Operation := CWE.InformationTransferRuntime.evaluate (⟨.body,.body,true⟩)

def bypass : Operation := CWE.InformationTransferRuntime.evaluate (⟨.none,.none,false⟩)

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.InformationTransferRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.InformationTransferRuntime.execute operation available request state history

end SourceInformationTransfer
