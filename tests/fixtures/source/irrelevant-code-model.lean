namespace SourceIrrelevantCode

open CWE.Material

def before : CWE.IrrelevantCode.Source.Inventory := material% GroundedSource.snippet1
def after : CWE.IrrelevantCode.Source.Inventory := material% GroundedSource.snippet3

def original := GroundedSource.snippet0
def edited := GroundedSource.snippet2

end SourceIrrelevantCode
