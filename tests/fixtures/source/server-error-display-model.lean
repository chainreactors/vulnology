namespace ServerErrorFixture

open CWE.Material CWE.ServerErrorDisplay.Source

def source := GroundedSource.snippet0
def publication : CWE.RuntimeErrorPublication.Java.Report := material% GroundedSource.snippet1
def policy : Review := material% GroundedSource.snippet2
def screen : BrowserReport := material% GroundedSource.snippet3
def receipts (revision : String) : Receipts := ⟨publication,screen,revision⟩

end ServerErrorFixture
