namespace ProtectionUsabilityFixture
open CWE.Material CWE.UI.Preview

def source := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def release : Approval := material% GroundedSource.snippet2
def receipt (sr rr : String) : Receipt := ⟨report, source, sr, rr, release⟩

end ProtectionUsabilityFixture
