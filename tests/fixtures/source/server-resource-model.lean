namespace ServerResourceFixture

open CWE.Material CWE.JavaObjectMethod CWE.ServerResources.Java

def source := GroundedSource.snippet0
def report : Calls.Report := material% GroundedSource.snippet1
def review : Option Review := material% GroundedSource.snippet2

end ServerResourceFixture
