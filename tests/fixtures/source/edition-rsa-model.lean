namespace EditionRSAFixture
open CWE.Material CWE.RSAPadding.Edition

def source := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def examples : Examples := material% GroundedSource.snippet2
def policy : Policy := material% GroundedSource.snippet3
def material (digest : String) : Material := ⟨report, examples, digest⟩

end EditionRSAFixture
