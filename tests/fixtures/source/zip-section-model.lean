namespace ZipSectionFixture
open CWE.Material CWE.ZipSection

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def crossed := comparison true
def contained := comparison false

end ZipSectionFixture
