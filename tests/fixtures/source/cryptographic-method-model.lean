namespace CryptoMethodFixture
open CWE.Material CWE.CryptographicMethod.Source

def source := GroundedSource.snippet0
def receipt : PythonSource.HashlibDigest.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def criterion : Criterion := material% GroundedSource.snippet3
def observed (revision : String) : Input := ⟨receipt, criterion, revision⟩

end CryptoMethodFixture
