namespace ReadingChangeFixture
open CWE.Material CWE.ReadingChange

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev comparison := rule

end ReadingChangeFixture
