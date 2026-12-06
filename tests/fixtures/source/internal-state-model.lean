namespace FolioStateFixture
open CWE.Material CWE.FolioRoute
def source := GroundedSource.snippet0
def receipt : Receipt := material% GroundedSource.snippet1
def review : CWE.InternalStateSource.Review := material% GroundedSource.snippet2
end FolioStateFixture
