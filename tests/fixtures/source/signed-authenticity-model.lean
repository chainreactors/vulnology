namespace SignedAuthenticityFixture
open CWE.Material CWE.SignedSamples

def source := GroundedSource.snippet0
def intake := GroundedSource.snippet1
def vectors : List Vector := material% GroundedSource.snippet2
def parser : Ed25519VerifySource.Report := material% GroundedSource.snippet3
def receipt : Report := material% GroundedSource.snippet4
def review : Review CWE.SignedAuthenticity.Policy := material% GroundedSource.snippet5
def materials : Materials := ⟨source, intake, vectors, parser, receipt⟩
end SignedAuthenticityFixture
