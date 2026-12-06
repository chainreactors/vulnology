namespace PointerMethodsFixture
open CWE.Material CWE.ReviewedClassSource

def source := GroundedSource.snippet0
def report : Report CWE.PointerMethodsSource.Field := material% GroundedSource.snippet1
def review : Option Review := material% GroundedSource.snippet2

end PointerMethodsFixture
