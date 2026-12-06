namespace PasswordComparisonFixture
open CWE.Material CWE.PasswordComparison.Source

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def kdfSource := GroundedSource.snippet3
def enrollment : CWE.PasswordHashWork.Source.Receipt := material% GroundedSource.snippet4
def input (sr rr : String) : Input := ⟨receipt,kdfSource,sr,enrollment,rr⟩

end PasswordComparisonFixture
