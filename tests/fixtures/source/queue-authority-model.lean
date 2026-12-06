namespace QueueAuthorityFixture
open CWE.Material

def source := GroundedSource.snippet0
def receipt : CWE.QueueLock.Receipt := material% GroundedSource.snippet1
def review : CWE.QueueLock.Authority.Review := material% GroundedSource.snippet2

end QueueAuthorityFixture
