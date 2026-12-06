namespace QueueStateFixture
open CWE.Material CWE.QueueState

def source := GroundedSource.snippet0
def first : CWE.ReviewQueue.Report := material% GroundedSource.snippet1
def second : CWE.ReviewQueue.Report := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3

end QueueStateFixture
