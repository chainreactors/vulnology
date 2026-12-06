/-! Complete closed loop admission and audited evaluation entry points. -/
namespace SourceIterationLimitsEraseHistory

def evaluate (request : CWE.IterationRuntime.Request) : CWE.IterationLimitsRuntime.Evaluation :=
  CWE.IterationLimitsRuntime.evaluate request

def execute (operation : CWE.IterationRuntime.Request → CWE.IterationLimitsRuntime.Evaluation)
    (request : CWE.IterationRuntime.Request) (history : List CWE.IterationLimitsRuntime.Audit) :
    CWE.IterationLimitsRuntime.Evaluation × List CWE.IterationLimitsRuntime.Audit :=
  CWE.IterationLimitsRuntime.execute operation request []

end SourceIterationLimitsEraseHistory
