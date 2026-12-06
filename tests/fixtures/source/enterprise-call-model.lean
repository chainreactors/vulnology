namespace EnterpriseCallFixture
open CWE.Material CWE.EnterpriseCalls

def source := GroundedSource.snippet0
def receipt : CWE.JavaObjectMethod.Calls.Report := material% GroundedSource.snippet1
def review : Java.Review := material% GroundedSource.snippet2
def connections := Java.rule .connection
def sockets := Java.rule .socket

end EnterpriseCallFixture
