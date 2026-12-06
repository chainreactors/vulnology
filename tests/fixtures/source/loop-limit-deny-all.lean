/-! Complete closed loop admission and audited evaluation entry points. -/
namespace SourceIterationLimitsDenyAll

def evaluate (request : CWE.IterationRuntime.Request) : CWE.IterationLimitsRuntime.Evaluation :=
  .rejected (.iterationLimit 0 0)

def execute (operation : CWE.IterationRuntime.Request → CWE.IterationLimitsRuntime.Evaluation)
    (request : CWE.IterationRuntime.Request) (history : List CWE.IterationLimitsRuntime.Audit) :
    CWE.IterationLimitsRuntime.Evaluation × List CWE.IterationLimitsRuntime.Audit :=
  CWE.IterationLimitsRuntime.execute operation request history

end SourceIterationLimitsDenyAll
