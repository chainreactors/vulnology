namespace SourceConstantPlacement

open CWE.Material

def implementation := GroundedSource.snippet0
def report : CWE.DataInitializerSource.Report := material% GroundedSource.snippet1
def approval : Option CWE.ConstantPlacementSource.Approval := material% GroundedSource.snippet2

end SourceConstantPlacement
