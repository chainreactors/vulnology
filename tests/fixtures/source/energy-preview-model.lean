namespace EnergyPreviewFixture
open CWE.Material CWE.PowerRestriction.Python

def source := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def calibration : Calibration := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3

end EnergyPreviewFixture
