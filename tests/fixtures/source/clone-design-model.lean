namespace CloneDesignFixture
open CWE.Material CWE.JavaObjectMethod CWE.CloneDeclaration.Source

def source := GroundedSource.snippet0
def receipt : Clones.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end CloneDesignFixture
