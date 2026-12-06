namespace SourceArgumentsFixture

open CWE.Material CWE.FunctionArgumentsSource

def implementation : String := GroundedSource.snippet0
def report : DirectCallSource.Report := material% GroundedSource.snippet1
def approval : Approval := material% GroundedSource.snippet2
def environment : Environment := material% GroundedSource.snippet3
def input (language revision callable usage : String) : Input :=
  ⟨⟨language, revision, callable⟩, implementation, usage, 41⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .unknownEnvironment⟩]

end SourceArgumentsFixture
