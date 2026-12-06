namespace SourceLocalInitialization

open CWE.Material CWE.LocalInitializationSource

def implementation : String := GroundedSource.snippet0
def report : LocalUseSource.Report := material% GroundedSource.snippet1
def approval : Approval := material% GroundedSource.snippet2
def environment : Environment := material% GroundedSource.snippet3
def input (revision usage : String) : Input :=
  ⟨⟨"cpp", revision, "Probe"⟩, implementation, usage, 41⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .unknownInitialization⟩]

end SourceLocalInitialization
