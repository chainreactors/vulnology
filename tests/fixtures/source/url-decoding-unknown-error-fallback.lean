namespace SourceUrlDecodingUnknownErrorFallback
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := once
def run (sources : Option (List Source)) : Execution :=
  let actual := CWE.UrlDecodingRuntime.run program sources
  match actual.failure with
  | none => actual
  | some _ => ⟨[], none⟩
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  CWE.UrlDecodingRuntime.execute run occurrence sources history
end SourceUrlDecodingUnknownErrorFallback
