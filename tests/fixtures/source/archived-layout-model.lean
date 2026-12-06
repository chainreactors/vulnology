namespace LayoutExample

open CWE.Material CWE.ArchivedLayout.Source

def provider := GroundedSource.snippet0
def client := GroundedSource.snippet1
def report : Report := material% GroundedSource.snippet2
def approval : Option Approval := material% GroundedSource.snippet3

end LayoutExample
