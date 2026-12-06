/-! Complete closed loop admission and audited evaluation entry points. -/
namespace SourceIterationLimitsUnknownFallback

def evaluate (request : CWE.IterationRuntime.Request) : CWE.IterationLimitsRuntime.Evaluation :=
  CWE.IterationLimitsRuntime.evaluate { request with allowance := some (request.allowance.getD 1) }

def execute (operation : CWE.IterationRuntime.Request → CWE.IterationLimitsRuntime.Evaluation)
    (request : CWE.IterationRuntime.Request) (history : List CWE.IterationLimitsRuntime.Audit) :
    CWE.IterationLimitsRuntime.Evaluation × List CWE.IterationLimitsRuntime.Audit :=
  CWE.IterationLimitsRuntime.execute operation request history

end SourceIterationLimitsUnknownFallback
