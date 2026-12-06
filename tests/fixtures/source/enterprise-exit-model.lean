namespace EnterpriseExitFixture

open CWE.Material CWE.EnterpriseExit.Java

def source := GroundedSource.snippet0
def receipt : CWE.JavaObjectMethod.Calls.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end EnterpriseExitFixture
