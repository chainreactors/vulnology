namespace FrameworkXMLFixture
open CWE.Material CWE.ValidationFramework.XML

def source := GroundedSource.snippet0
def candidate : CWE.XMLIntakeSource.Report := material% GroundedSource.snippet1
def reference : CWE.XMLIntakeSource.Report := material% GroundedSource.snippet2
def document := GroundedSource.snippet3
def submitted := GroundedSource.snippet4
def proper := GroundedSource.snippet5
def review : Option Review := material% GroundedSource.snippet6

end FrameworkXMLFixture
