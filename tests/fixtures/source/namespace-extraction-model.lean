namespace NamespaceAccessFixture
open CWE.Material CWE.NamespaceAccess

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : CWE.NamespaceExtraction.Review := material% GroundedSource.snippet2

end NamespaceAccessFixture
