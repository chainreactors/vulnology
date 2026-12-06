/-! Complete closed loop admission and audited evaluation entry points. -/
namespace SourceIterationLimitsDropErrors

def evaluate (request : CWE.IterationRuntime.Request) : CWE.IterationLimitsRuntime.Evaluation :=
  match CWE.IterationLimitsRuntime.evaluate request with
  | .rejected _ => .executed (.constant 0)
  | .executed (.invalid _) => .executed (.constant 0)
  | .executed (.ran execution) => .executed (.ran { execution with failure := none })
  | .executed (.constant value) => .executed (.constant value)

def execute (operation : CWE.IterationRuntime.Request → CWE.IterationLimitsRuntime.Evaluation)
    (request : CWE.IterationRuntime.Request) (history : List CWE.IterationLimitsRuntime.Audit) :
    CWE.IterationLimitsRuntime.Evaluation × List CWE.IterationLimitsRuntime.Audit :=
  CWE.IterationLimitsRuntime.execute operation request history

end SourceIterationLimitsDropErrors
