namespace OwnedPagesFixture
open CWE.Material CWE.OwnedPages.Python

def source := GroundedSource.snippet0
def receipt : Receipt := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev doubleFree := rule .doubleFree
abbrev useAfterFree := rule .useAfterFree

end OwnedPagesFixture
