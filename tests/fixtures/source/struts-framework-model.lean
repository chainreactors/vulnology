namespace StrutsApplicationFixture
open CWE.Material CWE.Struts.ApplicationSource

def source := GroundedSource.snippet0
def moduleReceipt : CWE.Struts.Source.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def validation := GroundedSource.snippet3
def dispatch : DispatchReport := material% GroundedSource.snippet4

end StrutsApplicationFixture
