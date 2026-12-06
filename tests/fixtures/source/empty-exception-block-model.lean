namespace EmptyExceptionBlockFixture

open CWE.Material CWE.EmptyExceptionBlock.Source

def input (revision callable : String) : Input := ⟨revision, callable, GroundedSource.snippet0⟩
def report : Report := material% GroundedSource.snippet1

end EmptyExceptionBlockFixture
