namespace SourceExpiredKey

open CWE.Material CWE.ExpiredKeySource

def implementation : String := GroundedSource.snippet0
def report : Ed25519VerifySource.Report := material% GroundedSource.snippet1
def approval : Approval := material% GroundedSource.snippet2
def environment : Environment := material% GroundedSource.snippet3
def input (revision usage : String) : Input :=
  ⟨⟨"go", revision, "Probe"⟩, implementation, usage, 41⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .missingConsumption⟩]

end SourceExpiredKey
