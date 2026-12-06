namespace SourceAssertion
open CWE.AssertionProtocol

def program : List Command := unsafeDisconnect

def transition : Operation := CWE.AssertionProtocol.step

def evaluate : Operation := CWE.AssertionProtocol.run (some program)

def execute (available : Option Environment) (request : Request) (state : Machine)
    (history : List Audit) : Machine × List Audit :=
  CWE.AssertionProtocol.execute evaluate available request state history

end SourceAssertion
