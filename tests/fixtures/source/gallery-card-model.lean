namespace GalleryCardFixture
open CWE.Material CWE.AspNetValidation.Replay

def source := GroundedSource.snippet0
def project := GroundedSource.snippet1
def receipt : Report := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3
def observed (revision : String) : Input := ⟨receipt,project,revision⟩

end GalleryCardFixture
