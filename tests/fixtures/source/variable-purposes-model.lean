namespace SourceVariablePurposes

open CWE.Material

def implementation := GroundedSource.snippet0
def report : SourceBindingUses.Report := material% GroundedSource.snippet1
def approval : Option CWE.VariablePurposes.Source.Approval := material% GroundedSource.snippet2

end SourceVariablePurposes
