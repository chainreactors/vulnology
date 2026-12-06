namespace PalettePropertyFixture
open CWE.Material CWE.PrototypeAttributeUpdate.Palette
def source := GroundedSource.snippet0
def project := GroundedSource.snippet1
def receipt : Report := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3
def observed (revision : String) : Material := ⟨receipt,project,revision⟩
end PalettePropertyFixture
