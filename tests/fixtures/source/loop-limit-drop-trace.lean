/-! Complete closed loop admission and audited evaluation entry points. -/
namespace SourceIterationLimitsDropTrace

def evaluate (request : CWE.IterationRuntime.Request) : CWE.IterationLimitsRuntime.Evaluation :=
  match CWE.IterationLimitsRuntime.evaluate request with
  | .executed (.ran execution) => .executed (.ran { execution with trace := [] })
  | .rejected reason => .rejected reason
  | .executed (.invalid reason) => .executed (.invalid reason)
  | .executed (.constant value) => .executed (.constant value)

def execute (operation : CWE.IterationRuntime.Request → CWE.IterationLimitsRuntime.Evaluation)
    (request : CWE.IterationRuntime.Request) (history : List CWE.IterationLimitsRuntime.Audit) :
    CWE.IterationLimitsRuntime.Evaluation × List CWE.IterationLimitsRuntime.Audit :=
  CWE.IterationLimitsRuntime.execute operation request history

end SourceIterationLimitsDropTrace
