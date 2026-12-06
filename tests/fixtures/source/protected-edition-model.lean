namespace ProtectedEditionFixture
open CWE.Material CWE.ProtectedInput.Edition

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Policy := material% GroundedSource.snippet2
def decoder := GroundedSource.snippet3

end ProtectedEditionFixture
