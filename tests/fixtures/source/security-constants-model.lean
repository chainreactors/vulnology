namespace SecurityConstantsFixture

open CWE.Material CWE.SecurityConstants.Source

def input (language revision callable : String) : Input :=
  ⟨language, revision, callable, GroundedSource.snippet0, GroundedSource.snippet2⟩
def report : ConstantReturnSource.Report := material% GroundedSource.snippet1

end SecurityConstantsFixture
