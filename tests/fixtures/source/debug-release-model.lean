namespace DebugReleaseFixture
open CWE.Material CWE.DebugRelease.Source

def source := GroundedSource.snippet0
def delivered := GroundedSource.snippet1
def receipt : Receipt := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3
def observed (revision : String) : Input := ⟨receipt, delivered, revision⟩

end DebugReleaseFixture
