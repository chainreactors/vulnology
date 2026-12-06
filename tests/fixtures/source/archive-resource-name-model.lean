namespace ArchiveResourceNameFixture
open CWE.Material CWE.ResourceNaming.Archive

def source := GroundedSource.snippet0
def receipt : CWE.FileOperandControl.Python.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev nameRule := rule .name
abbrev identifierRule := rule .identifier

end ArchiveResourceNameFixture
