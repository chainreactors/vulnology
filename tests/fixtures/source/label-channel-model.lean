namespace LabelChannelFixture
open CWE.Material CWE.ChannelBoundary.TLS

def source := GroundedSource.snippet0
def report : CWE.TLSExchange.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def driver := GroundedSource.snippet3
def contract : Contract := material% GroundedSource.snippet4
def material (dr cr : String) : Material := ⟨report,driver,dr,contract,cr⟩

end LabelChannelFixture
