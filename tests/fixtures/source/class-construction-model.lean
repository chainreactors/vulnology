namespace SourceClassConstruction

open CWE.Material CWE.ClassConstruction.Source

def implementation := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def approval : Option String := material% GroundedSource.snippet2
def file (revision : String) : CWE.ClassRelations.Source.File := ⟨revision, implementation⟩

end SourceClassConstruction
