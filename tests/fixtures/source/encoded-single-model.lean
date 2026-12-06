namespace SingleEncodingFixture

open CWE.Material CWE.EncodedInput.Single

def source := GroundedSource.snippet0
def receipt : CWE.TextCodec.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end SingleEncodingFixture
