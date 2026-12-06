namespace HandoffTransferSource
open CWE.Material

def source := GroundedSource.snippet0
def receipt : CWE.MutableHandoff.Source.Report := material% GroundedSource.snippet1
def review : CWE.HandoffTransfer.Review := material% GroundedSource.snippet2

end HandoffTransferSource
