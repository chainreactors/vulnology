namespace SourceUrlDecodingDropErrorAudit
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := once
def run (sources : Option (List Source)) : Execution :=
  CWE.UrlDecodingRuntime.run program sources
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  let actual := CWE.UrlDecodingRuntime.execute run occurrence sources history
  match actual.1.failure with
  | none => actual
  | some _ => (actual.1, history)
end SourceUrlDecodingDropErrorAudit
