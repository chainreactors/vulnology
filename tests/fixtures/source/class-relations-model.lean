namespace ClassRelationsFixture

open CWE.Material CWE.ClassRelations.Source

def file (revision : String) : File := ⟨revision, GroundedSource.snippet0⟩
def report : Report := material% GroundedSource.snippet1

end ClassRelationsFixture
