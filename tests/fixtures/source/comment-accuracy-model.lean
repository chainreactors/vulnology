namespace SourceCommentAccuracyFixture

open CWE.Material
open CWE.SourceCommentAccuracy.Source

def file (language revision callable : String) : CWE.CallableSource.File :=
  ⟨language, revision, callable, GroundedSource.snippet0⟩
def report : Report := material% GroundedSource.snippet1

end SourceCommentAccuracyFixture
