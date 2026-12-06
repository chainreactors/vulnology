namespace ControlFixture

open CWE.Material CWE.APIControlSource

def source := GroundedSource.snippet0
def parser : DirectCallSource.Report := material% GroundedSource.snippet1
def document := GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3
def materials (revision : String) : Materials := ⟨parser, document, revision⟩

end ControlFixture
