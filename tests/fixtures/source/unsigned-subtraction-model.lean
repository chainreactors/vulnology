namespace SourceUnsignedSubtraction

open CWE.Material CWE.UnsignedSubtractionSource

def implementation : String := GroundedSource.snippet0
def report : IntegerStoreSource.Report := material% GroundedSource.snippet1
def approval : Approval := material% GroundedSource.snippet2
def environment : Environment := material% GroundedSource.snippet3
def input (revision usage : String) : Input :=
  ⟨⟨"cpp", revision, "Probe"⟩, implementation, usage, 41⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .unknownEnvironment⟩]

end SourceUnsignedSubtraction
