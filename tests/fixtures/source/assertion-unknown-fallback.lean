namespace SourceAssertion
open CWE.AssertionProtocol

def program : List Command := repaired

def transition : Operation := CWE.AssertionProtocol.step

def evaluate (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  CWE.AssertionProtocol.run (some program) (some (available.getD CWE.AssertionExamples.environment)) request state

def execute (available : Option Environment) (request : Request) (state : Machine)
    (history : List Audit) : Machine × List Audit :=
  CWE.AssertionProtocol.execute evaluate available request state history

end SourceAssertion
