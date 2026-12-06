namespace SourceVariadicEvidence

open CWE.Material

def report : CWE.VariadicSignatureSource.Report := material% GroundedSource.snippet1

def arity := report.arity GroundedSource.snippet0

end SourceVariadicEvidence
