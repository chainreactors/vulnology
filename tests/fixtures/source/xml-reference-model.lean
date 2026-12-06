namespace XmlReferenceFixture
open CWE.Material CWE.XmlReferences.Source

def source := GroundedSource.snippet0
def receipt : CWE.DtdIntake.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end XmlReferenceFixture
