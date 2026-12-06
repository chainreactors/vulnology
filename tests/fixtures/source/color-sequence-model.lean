namespace ColorSequenceFixture
open CWE.Material CWE.ColorSequence

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

def limit := rule .limit
def exactValue := rule .exact
def valueRange := rule .range

end ColorSequenceFixture
