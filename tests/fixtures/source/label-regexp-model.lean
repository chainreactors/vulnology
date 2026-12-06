namespace LabelRegexpFixture
open CWE.Material CWE.LabelRegexp

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev regex := rule .regex
abbrev algorithm := rule .algorithm

end LabelRegexpFixture
