namespace SourceAssertion
open CWE.AssertionProtocol

def program : List Command := repaired

def transition : Operation := CWE.AssertionProtocol.step

def evaluate (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  emit request state state.pending ⟨state.physical,some (.error .unapprovedInput),.error .unapprovedInput⟩

def execute (available : Option Environment) (request : Request) (state : Machine)
    (history : List Audit) : Machine × List Audit :=
  CWE.AssertionProtocol.execute evaluate available request state history

end SourceAssertion
