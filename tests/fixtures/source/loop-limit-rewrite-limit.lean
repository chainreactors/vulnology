/-! Complete closed loop admission and audited evaluation entry points. -/
namespace SourceIterationLimitsRewriteLimit

def evaluate (request : CWE.IterationRuntime.Request) : CWE.IterationLimitsRuntime.Evaluation :=
  CWE.IterationLimitsRuntime.evaluate { request with allowance := request.input }

def execute (operation : CWE.IterationRuntime.Request → CWE.IterationLimitsRuntime.Evaluation)
    (request : CWE.IterationRuntime.Request) (history : List CWE.IterationLimitsRuntime.Audit) :
    CWE.IterationLimitsRuntime.Evaluation × List CWE.IterationLimitsRuntime.Audit :=
  CWE.IterationLimitsRuntime.execute operation request history

end SourceIterationLimitsRewriteLimit
