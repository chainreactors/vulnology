namespace RedundantCodeFixture

open CWE.Material CWE.RedundantCode.Source

def pair (language revision : String) : Pair := ⟨language, revision, "first", "second", GroundedSource.snippet0⟩
def left : SourceBodyTokens.Inventory := material% GroundedSource.snippet1
def right : SourceBodyTokens.Inventory := material% GroundedSource.snippet2

end RedundantCodeFixture
