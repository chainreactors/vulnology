namespace RotationPolicy

open CWE.Material CWE.PasswordAgingSource

def implementation := GroundedSource.snippet0
def config := GroundedSource.snippet1
def report : Report := material% GroundedSource.snippet2
def approval : Option Approval := material% GroundedSource.snippet3

end RotationPolicy
