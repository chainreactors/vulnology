namespace NegotiatedProtocolFixture
open CWE.Material CWE.CryptographicMethod.TLS

def source := GroundedSource.snippet0
def receipt : CWE.TLSExchange.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def criterion : Criterion := material% GroundedSource.snippet3
def observed (revision : String) : Input := ⟨receipt, criterion, revision⟩

end NegotiatedProtocolFixture
