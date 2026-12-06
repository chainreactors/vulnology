namespace SourceStringLength

open CWE.Material CWE.StringLengthSource

def implementation : String := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def approval : Approval := material% GroundedSource.snippet2
def environment : Environment := material% GroundedSource.snippet3
def input (revision usage : String) : Input :=
  ⟨⟨"typescript", revision, "Probe"⟩, implementation, usage, 41⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .missingReturn⟩]

end SourceStringLength
