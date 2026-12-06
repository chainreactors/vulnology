namespace LowLevelFunctionalityFixture

open CWE.Material CWE.LowLevelFunctionality.Source

def implementation : String := GroundedSource.snippet0
def report : DirectCallSource.Report := material% GroundedSource.snippet1
def approval : Approval := material% GroundedSource.snippet2
def environment : CWE.FunctionArgumentsSource.Environment := material% GroundedSource.snippet3
def input (language revision callable usage specification : String) : Input :=
  ⟨⟨⟨language, revision, callable⟩, implementation, usage, 41⟩,
    ⟨.framework, "managed-runtime", "1"⟩, specification⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .unknownLowLevel⟩]

end LowLevelFunctionalityFixture
