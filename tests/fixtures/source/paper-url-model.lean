namespace SchemeCallerFixture
open CWE.Material CWE.CustomScheme.Source

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Policy := material% GroundedSource.snippet2
def registration : Registration := material% GroundedSource.snippet3
def materials (revision : String) : Materials := ⟨receipt,registration,revision⟩

end SchemeCallerFixture
