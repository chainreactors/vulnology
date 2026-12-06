namespace FixedClearChoiceFixture
open CWE.Material CWE.WriteChoice.FixedClear

def source := GroundedSource.snippet0
def ir := GroundedSource.snippet1
def inventory : CWE.CompilerBufferClear.Source.Inventory := material% GroundedSource.snippet2
def boundary : CWE.CompilerBufferClear.Source.Approval := material% GroundedSource.snippet3
def review : Review := material% GroundedSource.snippet4

def materials (sr irRevision rr : String) : Materials := ⟨inventory, boundary, sr, irRevision, rr⟩

end FixedClearChoiceFixture
