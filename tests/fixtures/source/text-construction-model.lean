namespace SourceTextConstruction

open CWE.Material CWE.TextConstructionSource

def implementation := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def approval : Option Report := material% GroundedSource.snippet2

end SourceTextConstruction
