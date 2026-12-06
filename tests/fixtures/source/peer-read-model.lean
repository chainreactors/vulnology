namespace PeerReadFixture
open CWE.Material CWE.PeerRead

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev access := rule

end PeerReadFixture
