namespace PrivilegedAPIFixture
open CWE.Material CWE.PrivilegedAPI.Source

def source := GroundedSource.snippet0
def parser : DirectCallSource.Report := material% GroundedSource.snippet1
def document := GroundedSource.snippet2
def control : CWE.APIControlSource.Review := material% GroundedSource.snippet3
def review : Review := material% GroundedSource.snippet4
def materials (revision : String) : Materials := ⟨⟨parser,document,revision⟩,control⟩

end PrivilegedAPIFixture
