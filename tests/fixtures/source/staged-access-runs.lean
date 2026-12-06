namespace PythonAccessDecision

open CWE.Material CWE.StagedSignInSource CWE.StagedAccessReplay

def source := GroundedSource.snippet0
def aloneDenied : Report := material% GroundedSource.snippet1
def aloneAllowed : Report := material% GroundedSource.snippet2
def bothDenied : Report := material% GroundedSource.snippet3
def primaryDenied : Report := material% GroundedSource.snippet4
def additionalDenied : Report := material% GroundedSource.snippet5
def bothAllowed : Report := material% GroundedSource.snippet6

def runs : Runs
  | false, none => aloneDenied
  | true, none => aloneAllowed
  | false, some false => bothDenied
  | false, some true => primaryDenied
  | true, some false => additionalDenied
  | true, some true => bothAllowed

end PythonAccessDecision
