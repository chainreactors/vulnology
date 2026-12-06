namespace DocumentPreview

open CWE.Material CWE.PreviewAuthorization

def implementation := GroundedSource.snippet0
def grants : List (Nat × Nat) := material% GroundedSource.snippet1
def report : Report := material% GroundedSource.snippet2
def approval : Option Approval := material% GroundedSource.snippet3

end DocumentPreview
