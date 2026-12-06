namespace DesignConsistencyFixture

open CWE.Material CWE.DesignConsistency.Source

def implementation : String := GroundedSource.snippet0
def documentation : String := GroundedSource.snippet2
def input (language revision callable : String) : Input :=
  ⟨language, revision, callable, implementation, documentation⟩
def report : ConstantReturnSource.Report := material% GroundedSource.snippet1

end DesignConsistencyFixture
