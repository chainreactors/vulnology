namespace InnerClassFixture
open CWE.Material CWE.InnerClass.Java

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
end InnerClassFixture
