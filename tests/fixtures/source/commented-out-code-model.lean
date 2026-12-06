namespace CommentedOutCodeFixture

open CWE.Material
open CWE.CommentedOutCode.Source

def file (language revision callable : String) : CWE.CallableSource.File :=
  ⟨language, revision, callable, GroundedSource.snippet0⟩
def report : Report := material% GroundedSource.snippet1
def policy : Policy := material% GroundedSource.snippet2

end CommentedOutCodeFixture
