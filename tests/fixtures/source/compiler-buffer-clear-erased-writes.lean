namespace SourceBufferClear

open CWE.Material

def original := GroundedSource.snippet0
def optimized := GroundedSource.snippet1
def actualInput : CWE.CompilerBufferClear.Source.Inventory := material% GroundedSource.snippet2
def input := {actualInput with target_clear_count := 0}

def policy : CWE.CompilerBufferClear.Source.Approval := material% GroundedSource.snippet3
abbrev model := CWE.CompilerBufferClear.Source.model input policy

end SourceBufferClear
