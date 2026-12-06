namespace SourceTextCPU

open CWE.Material CWE.TextCPUSource

def implementation := GroundedSource.snippet0
def actual : CWE.TextConstructionSource.Report := material% GroundedSource.snippet1
def alternative : CWE.TextConstructionSource.Report := material% GroundedSource.snippet2
def driver := GroundedSource.snippet3
def workload : Workload := material% GroundedSource.snippet4
def approval : Approval := material% GroundedSource.snippet5
def receipt : Receipt := material% GroundedSource.snippet6

def input (sourceRevision driverRevision workloadRevision : String) : Inputs :=
  ⟨implementation, actual, alternative, workload, receipt, sourceRevision, driverRevision, workloadRevision⟩

end SourceTextCPU
