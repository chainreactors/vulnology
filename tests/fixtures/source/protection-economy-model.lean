namespace ProtectionEconomyFixture
open CWE.Material CWE.UI.Preview CWE.ProtectionDesign.Preview

def source := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def release : Approval := material% GroundedSource.snippet2
def alternativeSource := GroundedSource.snippet3
def alternativeReport : Report := material% GroundedSource.snippet4
def alternativeRelease : Approval := material% GroundedSource.snippet5
def policy : Policy := material% GroundedSource.snippet6

def current (sr rr : String) : Receipt := ⟨report, source, sr, rr, release⟩
def alternative (sr rr : String) : Receipt := ⟨alternativeReport, alternativeSource, sr, rr, alternativeRelease⟩

end ProtectionEconomyFixture
