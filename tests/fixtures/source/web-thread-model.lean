namespace WebThreadFixture

open CWE.Material

def source := GroundedSource.snippet0
def receipt : CWE.JavaObjectMethod.Calls.Report := material% GroundedSource.snippet1
def review : CWE.WebThreads.Java.Review := material% GroundedSource.snippet2

end WebThreadFixture
