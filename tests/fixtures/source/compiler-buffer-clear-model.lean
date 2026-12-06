namespace SourceBufferClear

open CWE.Material

def original := GroundedSource.snippet0
def optimized := GroundedSource.snippet1
def input : CWE.CompilerBufferClear.Source.Inventory := material% GroundedSource.snippet2
def policy : CWE.CompilerBufferClear.Source.Approval := material% GroundedSource.snippet3
abbrev model := CWE.CompilerBufferClear.Source.model input policy

end SourceBufferClear
