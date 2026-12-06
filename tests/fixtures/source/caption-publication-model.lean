namespace CaptionPublicationFixture
open CWE.Material CWE.GenerativeOutputBoundary.Caption

def source := GroundedSource.snippet0
def receipt : Receipt := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def producerSource := GroundedSource.snippet3
def producer : CWE.CaptionReplay.Report := material% GroundedSource.snippet4
def material (pr rr : String) : Materials := ⟨receipt, producerSource, producer, pr, rr⟩

end CaptionPublicationFixture
